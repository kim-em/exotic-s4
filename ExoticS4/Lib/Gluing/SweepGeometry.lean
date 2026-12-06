module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Determinant

/-!
# The cut geometry for the width clause of F:4.4

F l.2485–2496 and X l.2025–2028. The cut system belongs to the geometric face.
Widths count intersections of its prescribed tori with a framed presentation,
with one count for each color. The same collar supplies the two pieces of each
smaller-width factorization, with a common middle face and restricted lift.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Set
open scoped Manifold ContDiff Topology

/-- Coordinates for the normal framing of a wire, also the model of the oriented torus. -/
abbrev SweepNormal := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

/-- A finite system of disjoint torus collars in a fixed geometric face (F l.2485–2496).
The lift family and its restrictions are inputs from relative Thom trivializations
(F l.943–946, 2954–2961). The two outer band faces have coordinates `±1/2`. -/
structure SweepGeometry (M : Type) [TopologicalSpace M] where
  /-- The smooth atlas of the fixed ambient face. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [smooth : IsManifold (𝓡 3) ∞ M]
  /-- The number of designated pairwise disjoint cuts. -/
  numCuts : ℕ
  /-- The number of primary colors. -/
  numColors : ℕ
  /-- The prescribed smooth open collar at each torus (F l.2485–2488). -/
  collar : Fin numCuts →
    PartialDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3)
      ((Circle × Circle) × ℝ) M ∞
  collar_source : ∀ t, (collar t).source = univ ×ˢ Ioo (-1 : ℝ) 1
  collar_disjoint : Pairwise fun t t' => Disjoint (collar t).target (collar t').target
  /-- Lifts of the geometric colored configuration over the indicated region. -/
  Lift : Set M → (Fin numColors → Set M) → Type
  /-- Restrict the prescribed lift to a subregion (F l.2958–2961). -/
  restrictLift : ∀ {A B : Set M} {wire : Fin numColors → Set M},
    B ⊆ A → Lift A wire → Lift B (fun i => wire i ∩ B)

namespace SweepGeometry

variable {M : Type} [TopologicalSpace M] (G : SweepGeometry M)

/-- The slice of the prescribed collar at the specified height. -/
def slice (t : Fin G.numCuts) (s : ℝ) : Set M :=
  G.collar t '' (univ ×ˢ {s})

/-- A closed slab in the prescribed collar. -/
def slab (t : Fin G.numCuts) (a b : ℝ) : Set M :=
  G.collar t '' (univ ×ˢ Icc a b)

theorem slice_subset_slab (t : Fin G.numCuts) {s a b : ℝ} (h : s ∈ Icc a b) :
    G.slice t s ⊆ G.slab t a b :=
  image_mono (prod_mono_right (singleton_subset_iff.mpr h))

/-- The framed, colored wires in the actual ambient face, with their prescribed lift
(F l.218–230, 2485–2496). The framing is a regular defining germ. -/
structure LiftedPresentation where
  /-- The embedded wire carrier in each color. -/
  wire : Fin G.numColors → Set M
  wire_disjoint : Pairwise fun i j => Disjoint (wire i) (wire j)
  compact : ∀ i, IsCompact (wire i)
  /-- The normal defining germ in each color. -/
  frame : Fin G.numColors → M → SweepNormal
  framed : letI := G.charted
    ∀ i x, x ∈ wire i →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, SweepNormal) ∞ (frame i) x ∧
      Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, SweepNormal) (frame i) x) ∧
      (wire i =ᶠ[𝓝 x] frame i ⁻¹' {0})
  frame_zero : ∀ i x, x ∈ wire i → frame i x = 0
  /-- The chosen lift of the entire framed presentation. -/
  lift : G.Lift univ wire

namespace LiftedPresentation

variable {G} (p : G.LiftedPresentation)

/-- The actual colored configuration on a subregion. -/
def configuration (A : Set M) : Fin G.numColors → Set M :=
  fun i => p.wire i ∩ A

/-- The restriction of the prescribed lift to an actual subregion. -/
def liftOn (A : Set M) : G.Lift A (p.configuration A) :=
  G.restrictLift (subset_univ A) p.lift

/-- The normal framing pulled back to a torus slice. Its regular zeros are
the wire intersections, with orientation given by the framing and the torus. -/
def sliceFrame (t : Fin G.numCuts) (s : ℝ) (i : Fin G.numColors) (x : Circle × Circle) :
    SweepNormal :=
  p.frame i (G.collar t (x, s))

/-- The geometric intersection points in the torus coordinates. On a collar slice
these coordinates are injective, so every point has exactly one coordinate. -/
def feet (t : Fin G.numCuts) (s : ℝ) (i : Fin G.numColors) : Set (Circle × Circle) :=
  {x | G.collar t (x, s) ∈ p.wire i}

/-- The unsigned count of the actual intersections. Used at transverse levels,
where the intersection types are finite. -/
def widthAt (t : Fin G.numCuts) (s : ℝ) (i : Fin G.numColors) : ℕ :=
  Nat.card (p.configuration (G.slice t s) i)

/-- Regularity of the framing restricted to the torus is transversality to the wires. -/
def Transverse (t : Fin G.numCuts) (s : ℝ) : Prop :=
  ∀ i, Finite (p.configuration (G.slice t s) i) ∧ ∀ x ∈ p.feet t s i,
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) ∞ (p.sliceFrame t s i) x ∧
    Function.Surjective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal)
      (p.sliceFrame t s i) x)

/-- The two orientations of the feet have equal counts, independently in each color.
The sign is obtained from the normal framing, using the product orientation of the torus. -/
def Balanced (t : Fin G.numCuts) (s : ℝ) : Prop :=
  ∀ i,
    let d := fun x => (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal)
      (p.sliceFrame t s i) x).toLinearMap.det
    Nat.card {x : p.feet t s i // 0 < d x} = Nat.card {x : p.feet t s i // d x < 0}

/-- The tangle in the band is a product of plain framed wires. Compare the defining
germs on an open neighborhood of the product wires in the collar (F l.2491–2492). -/
def IdentityBand (t : Fin G.numCuts) : Prop :=
  ∀ i,
    (∀ (x : Circle × Circle) (s : ℝ), s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      (G.collar t (x, s) ∈ p.wire i ↔ x ∈ p.feet t 0 i)) ∧
    ∃ U : Set ((Circle × Circle) × ℝ), IsOpen U ∧
      p.feet t 0 i ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ U ∧
      EqOn (fun z => p.frame i (G.collar t z)) (fun z => p.sliceFrame t 0 i z.1)
        (U ∩ (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))

/-- Equality of the configurations and their prescribed lifts on an outer face. -/
def SameFace (q : G.LiftedPresentation) (t : Fin G.numCuts) (s : ℝ) : Prop :=
  p.configuration (G.slice t s) = q.configuration (G.slice t s) ∧
  HEq (p.liftOn (G.slice t s)) (q.liftOn (G.slice t s)) ∧
  ∀ i x, x ∈ p.feet t s i → p.sliceFrame t s i =ᶠ[𝓝 x] q.sliceFrame t s i

/-- At a middle level the two pieces are restrictions of the same framed tangle in the collar.
Their seam restrictions have the same actual configuration and the same lift
(F l.2920–2923, 2954–2961). Outside this collar the presentation is retained. -/
structure FactorizationAt (t : Fin G.numCuts) (s : ℝ) : Prop where
  interior : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  transverse : p.Transverse t s
  lower_lift : HEq (G.restrictLift (G.slice_subset_slab t ⟨interior.1.le, le_rfl⟩)
    (p.liftOn (G.slab t (-(1 / 2)) s))) (p.liftOn (G.slice t s))
  upper_lift : HEq (G.restrictLift (G.slice_subset_slab t ⟨le_rfl, interior.2.le⟩)
    (p.liftOn (G.slab t s (1 / 2)))) (p.liftOn (G.slice t s))

end LiftedPresentation

/-- An adapted lifted presentation is transverse at every specified cut (F l.2485–2496). -/
structure AdaptedPresentation extends G.LiftedPresentation where
  transverse : ∀ t, toLiftedPresentation.Transverse t 0

namespace AdaptedPresentation

variable {G} (p : G.AdaptedPresentation)

/-- X l.2025–2028. The width tuple at the original cut levels. -/
def width (t : Fin G.numCuts) (i : Fin G.numColors) : ℕ :=
  p.toLiftedPresentation.widthAt t 0 i

/-- At an adapted cut an actual intersection forces positive width (X l.2025–2028). -/
theorem width_pos_iff (t : Fin G.numCuts) (i : Fin G.numColors) :
    0 < p.width t i ↔ (p.toLiftedPresentation.configuration (G.slice t 0) i).Nonempty :=
  ⟨fun h => Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1,
    fun h => Nat.card_pos_iff.mpr ⟨Set.nonempty_coe_sort.mpr h, (p.transverse t i).1⟩⟩

/-- The smaller-width generator condition in F l.2491–2496, 2954–2976. The specified
two outer lifts are retained. At the selected cut measure the actual middle configuration.
At every disjoint cut measure the glued tangle with the original cut coordinate. -/
def LowerFactorization (q : G.AdaptedPresentation) (t : Fin G.numCuts)
    (i : Fin G.numColors) : Prop :=
  q.toLiftedPresentation.SameFace p.toLiftedPresentation t (-(1 / 2)) ∧
  q.toLiftedPresentation.SameFace p.toLiftedPresentation t (1 / 2) ∧
  ∃ s, q.toLiftedPresentation.FactorizationAt t s ∧
    q.toLiftedPresentation.widthAt t s i < p.width t i ∧
    (∀ j, j ≠ i → q.toLiftedPresentation.widthAt t s j ≤ p.width t j) ∧
    ∀ t' j, t' ≠ t → q.width t' j ≤ p.width t' j

end AdaptedPresentation

end SweepGeometry

end ExoticS4
