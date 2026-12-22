module

public import ExoticS4.Lib.Gluing.CutGeometry
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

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

/-- The ordered pair of counterclockwise circle orientations on a cut torus
(F l.2814–2817, X l.2233–2235). -/
def cutTorusOrientation :
    TauCeti.Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle) (Fin 2) :=
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  Complex.orientation.sphereOrientation.prod Complex.orientation.sphereOrientation

/-- A finite system of disjoint torus collars in a fixed geometric face (F l.2485–2496).
The two outer band faces have coordinates `±1/2` (F l.2485–2496, 2954–2961). -/
structure SweepGeometry (M : Type) [TopologicalSpace M] (_ : ThomModel) where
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
  /-- Use the same normal coordinates as the product torus when testing the signs of feet. -/
  normalCoordinates : E2 ≃L[ℝ] SweepNormal

namespace SweepGeometry

variable {M : Type} [TopologicalSpace M] {T : ThomModel} (G : SweepGeometry M T)

/-- The normal frame is oriented by the ordered coordinates of the original
defining germ, transported through the specified linear chart (F l.220–228). -/
def normalOrientation : TauCeti.Manifold.Orientation 𝓘(ℝ, SweepNormal) SweepNormal (Fin 2) :=
  TauCeti.Manifold.Orientation.model
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.map _
      G.normalCoordinates.toLinearEquiv)
    (by simp [SweepNormal, Module.finrank_prod])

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
  /-- The underlying framed link, with its actual normal defining germ. -/
  surface : SurfaceData M
  carrier_eq : surface.carrier = ⋃ i, wire i
  framed : letI := G.charted
    ∀ i x, x ∈ wire i →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞ surface.f x ∧
      Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, E2) surface.f x) ∧
      (wire i =ᶠ[𝓝 x] surface.f ⁻¹' {0})
  /-- The actual Thom collapse and the chosen lift of the whole framed link. -/
  lift : FramedLift T surface
  /-- Each colour has its own integral Thom nullhomotopy on the ambient face.
  Its zero fibre is that colour, with the same framed normal germ (X l.2229–2235). -/
  colorLift : ∀ i, FramedLift T (⟨wire i, surface.f⟩ : SurfaceData M)

namespace LiftedPresentation

variable {G} (p : G.LiftedPresentation)

/-- The actual colored configuration on a subregion. -/
def configuration (A : Set M) : Fin G.numColors → Set M :=
  fun i => p.wire i ∩ A

/-- The restriction of the prescribed lift to an actual subregion. -/
def liftOn (A : Set M) : FramedLift T (p.surface.pullback (Subtype.val : A → M)) :=
  p.lift.pullback ⟨Subtype.val, continuous_subtypeVal⟩

/-- The normal framing pulled back to a torus slice. Its regular zeros are
the wire intersections, with orientation given by the framing and the torus. -/
def sliceFrame (t : Fin G.numCuts) (s : ℝ) (x : Circle × Circle) : SweepNormal :=
  G.normalCoordinates (p.surface.f (G.collar t (x, s)))

/-- The geometric intersection points in the torus coordinates. On a collar slice
these coordinates are injective, so every point has exactly one coordinate. -/
def feet (t : Fin G.numCuts) (s : ℝ) (i : Fin G.numColors) : Set (Circle × Circle) :=
  {x | G.collar t (x, s) ∈ p.wire i}

/-- The collar coordinates enumerate exactly the actual feet at an interior level. -/
def feetEquivConfiguration (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (i : Fin G.numColors) : p.feet t s i ≃ p.configuration (G.slice t s) i :=
  Equiv.ofBijective
    (fun x => ⟨G.collar t (x, s), x.property, ⟨(x, s), ⟨mem_univ _, rfl⟩, rfl⟩⟩) (by
      constructor
      · intro x y h
        apply Subtype.ext
        exact congrArg Prod.fst ((G.collar t).injOn
          (by rw [G.collar_source]; exact ⟨mem_univ _, hs⟩)
          (by rw [G.collar_source]; exact ⟨mem_univ _, hs⟩) (congrArg Subtype.val h))
      · rintro ⟨y, hy, ⟨x, u⟩, ⟨_, rfl⟩, rfl⟩
        exact ⟨⟨x, hy⟩, rfl⟩)

/-- The determinant of the framed normal derivative in the product torus
coordinates. Its sign orients a transverse foot (F l.2814–2817). -/
def footDet (t : Fin G.numCuts) (s : ℝ) (x : Circle × Circle) : ℝ :=
  |(mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) (p.sliceFrame t s) x).toLinearMap.det| *
    (TauCeti.Manifold.Orientation.orientationSign cutTorusOrientation G.normalOrientation
      (p.sliceFrame t s) x : ℤ)

/-- The unsigned count of the actual intersections. Used at transverse levels,
where the intersection types are finite. -/
def widthAt (t : Fin G.numCuts) (s : ℝ) (i : Fin G.numColors) : ℕ :=
  Nat.card (p.configuration (G.slice t s) i)

/-- Regularity of the framing restricted to the torus is transversality to the wires. -/
def Transverse (t : Fin G.numCuts) (s : ℝ) : Prop :=
  ∀ i, Finite (p.configuration (G.slice t s) i) ∧ ∀ x ∈ p.feet t s i,
    ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) ∞ (p.sliceFrame t s) x ∧
    Function.Surjective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal)
      (p.sliceFrame t s) x)

/-- At a transverse foot the determinant is nonzero and its sign uses the given
torus and normal orientations (X l.2233–2235, F l.2814–2817). -/
theorem transverse_footDet (t : Fin G.numCuts) (s : ℝ) (h : p.Transverse t s)
    (i : Fin G.numColors) (x : p.feet t s i) :
    p.footDet t s x ≠ 0 ∧ (SignType.sign (p.footDet t s x) : ℤ) =
      TauCeti.Manifold.Orientation.orientationSign cutTorusOrientation G.normalOrientation
        (p.sliceFrame t s) x :=
  have reg := ((h i).2 x x.property).2
  have hinv := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (A := mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal) (p.sliceFrame t s) x.val) rfl).2 reg
  have hraw : (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, SweepNormal)
      (p.sliceFrame t s) x.val).toLinearMap.det ≠ 0 := fun hz =>
    (LinearMap.range_lt_top_of_det_eq_zero hz).ne (LinearMap.range_eq_top.mpr reg)
  have signs := TauCeti.Manifold.Orientation.orientationSign_eq_one_or_eq_neg_one
    (o := cutTorusOrientation) (o' := G.normalOrientation) hinv
  show _ from by
    rcases signs with e | e <;>
      simp [footDet, e, hraw,
        sign_pos (abs_pos.mpr hraw), sign_neg (neg_lt_zero.mpr (abs_pos.mpr hraw))]

/-- The two orientations of the feet have equal counts, independently in each color.
The sign is obtained from the normal framing, using the product orientation of the torus. -/
def Balanced (t : Fin G.numCuts) (s : ℝ) : Prop :=
  ∀ i, Nat.card {x : p.feet t s i // 0 < p.footDet t s x} =
    Nat.card {x : p.feet t s i // p.footDet t s x < 0}

/-- At a transverse cut, every actual intersection contributes to exactly
one of the two orientation counts (F l.2491–2496 and 2814–2817). -/
theorem widthAt_eq_signedCounts (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (i : Fin G.numColors) (h : p.Transverse t s) :
    p.widthAt t s i = Nat.card {x : p.feet t s i // 0 < p.footDet t s x} +
      Nat.card {x : p.feet t s i // p.footDet t s x < 0} := by
  classical
  let e := p.feetEquivConfiguration t hs i
  let : Finite (p.configuration (G.slice t s) i) := (h i).1
  let : Finite (p.feet t s i) := Finite.of_equiv _ e.symm
  have negative (x : p.feet t s i) : ¬ 0 < p.footDet t s x ↔ p.footDet t s x < 0 := by
    have hdet := (p.transverse_footDet t s h i x).1
    exact not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left hdet))
  let split := (Equiv.sumCompl (fun x : p.feet t s i => 0 < p.footDet t s x)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight negative))
  exact (Nat.card_congr (e.symm.trans split)).trans Nat.card_sum

/-- The tangle in the band is a product of plain framed wires. Compare the defining
germs on an open neighborhood of the product wires in the collar (F l.2491–2492). -/
def IdentityBand (t : Fin G.numCuts) : Prop :=
  ∀ i,
    (∀ (x : Circle × Circle) (s : ℝ), s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      (G.collar t (x, s) ∈ p.wire i ↔ x ∈ p.feet t 0 i)) ∧
    ∃ U : Set ((Circle × Circle) × ℝ), IsOpen U ∧
      p.feet t 0 i ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ U ∧
      EqOn (fun z => G.normalCoordinates (p.surface.f (G.collar t z)))
        (fun z => p.sliceFrame t 0 z.1)
        (U ∩ (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))

/-- Equality of the configurations and their prescribed lifts on an outer face. -/
def SameFace (q : G.LiftedPresentation) (t : Fin G.numCuts) (s : ℝ) : Prop :=
  p.configuration (G.slice t s) = q.configuration (G.slice t s) ∧
  (∀ x : G.slice t s, p.lift.collapse x = q.lift.collapse x) ∧
  (∀ x : G.slice t s, ∀ u, p.lift.path (u, x) = q.lift.path (u, x)) ∧
  (∀ i (x : G.slice t s), (p.colorLift i).collapse x = (q.colorLift i).collapse x) ∧
  (∀ i (x : G.slice t s) u, (p.colorLift i).path (u, x) = (q.colorLift i).path (u, x)) ∧
  ∀ i x, x ∈ p.feet t s i → p.sliceFrame t s =ᶠ[𝓝 x] q.sliceFrame t s

/-- At a middle level the two pieces are restrictions of the same framed tangle in the collar.
Their seam restrictions have the same actual configuration and the same lift
(F l.2920–2923, 2954–2961). Outside this collar the presentation is retained. -/
structure FactorizationAt (t : Fin G.numCuts) (s : ℝ) : Prop where
  interior : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  transverse : p.Transverse t s

/-- The two actual pieces have identical restrictions of the Thom collapse and its
entire nullhomotopy on the chosen common level (F l.2954–2961). -/
theorem FactorizationAt.sameMiddleLift {t : Fin G.numCuts} {s : ℝ} (h : p.FactorizationAt t s)
    (x : G.slice t s) :
    let below : G.slab t (-(1 / 2)) s :=
      ⟨x, G.slice_subset_slab t ⟨h.interior.1.le, le_rfl⟩ x.property⟩
    let above : G.slab t s (1 / 2) :=
      ⟨x, G.slice_subset_slab t ⟨le_rfl, h.interior.2.le⟩ x.property⟩
    (p.liftOn _).collapse below = (p.liftOn _).collapse above ∧
    ∀ u, (p.liftOn _).path (u, below) = (p.liftOn _).path (u, above) :=
  ⟨rfl, fun _ => rfl⟩

end LiftedPresentation

/-- An adapted lifted presentation is transverse at every specified cut (F l.2485–2496). -/
structure AdaptedPresentation extends G.LiftedPresentation where
  /-- With one primary color, its prescribed lift is the lift of the whole link. -/
  singleColor_lift : G.numColors = 1 → ∀ i, HEq (toLiftedPresentation.colorLift i)
    toLiftedPresentation.lift
  transverse : ∀ t, toLiftedPresentation.Transverse t 0

namespace AdaptedPresentation

variable {G} (p : G.AdaptedPresentation)

/-- The framed surface and its prescribed lift determine a one-color adapted presentation. -/
theorem eq_of_surface_eq_of_lift_heq (q : G.AdaptedPresentation) (one : G.numColors = 1)
    (hs : p.surface = q.surface) (hl : HEq p.lift q.lift) : p = q := by
  have hw : p.wire = q.wire := by
    let : Subsingleton (Fin G.numColors) := by
      rw [one]
      infer_instance
    funext i
    have wire_eq_carrier (r : G.AdaptedPresentation) : r.wire i = r.surface.carrier := by
      rw [r.carrier_eq]
      exact Set.Subset.antisymm (Set.subset_iUnion _ _) (Set.iUnion_subset (fun j =>
        (Subsingleton.elim j i) ▸ Set.Subset.rfl))
    rw [wire_eq_carrier p, wire_eq_carrier q, hs]
  have hc (i) := (p.singleColor_lift one i).trans (hl.trans (q.singleColor_lift one i).symm)
  rcases p with ⟨⟨w, _, _, s, _, _, l, c⟩, _, _⟩
  rcases q with ⟨⟨w', _, _, s', _, _, l', c'⟩, _, _⟩
  change s = s' at hs
  change w = w' at hw
  cases hs
  cases hw
  have colors_eq : c = c' := funext (fun i => eq_of_heq (hc i))
  have lift_eq : l = l' := eq_of_heq hl
  cases colors_eq
  cases lift_eq
  rfl

/-- X l.2025–2028. The width tuple at the original cut levels. -/
def width (t : Fin G.numCuts) (i : Fin G.numColors) : ℕ :=
  p.toLiftedPresentation.widthAt t 0 i

/-- At an adapted cut an actual intersection forces positive width (X l.2025–2028). -/
theorem width_pos_iff (t : Fin G.numCuts) (i : Fin G.numColors) :
    0 < p.width t i ↔ (p.toLiftedPresentation.configuration (G.slice t 0) i).Nonempty :=
  ⟨fun h => Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1,
    fun h => Nat.card_pos_iff.mpr ⟨Set.nonempty_coe_sort.mpr h, (p.transverse t i).1⟩⟩

/-- In a balanced color each orientation accounts for half the geometric
width. This gives the foot count for the two passage directions in
F l.2814–2822. -/
theorem width_eq_twice_signedCounts (t : Fin G.numCuts) (i : Fin G.numColors)
    (h : p.toLiftedPresentation.Balanced t 0) :
    let L := p.toLiftedPresentation
    p.width t i = 2 * Nat.card {x : L.feet t 0 i // 0 < L.footDet t 0 x} ∧
      p.width t i = 2 * Nat.card {x : L.feet t 0 i // L.footDet t 0 x < 0} := by
  have count := p.toLiftedPresentation.widthAt_eq_signedCounts t (s := 0) (by norm_num) i
    (p.transverse t)
  exact ⟨by rw [width, count, ← h i, two_mul], by rw [width, count, h i, two_mul]⟩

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
