/-
Simultaneous framed coordinates at a common surface (F l.700-713).
-/
module

public import ExoticS4.Lib.Movie.Germs
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# One chart for all faces of a transverse common surface

The coordinate map is `(f, normal)`, with the *original* defining map `f` in its
first component. Its local inverse therefore preserves the entire normal framing
and all subsets specified in the common surface's normal plane simultaneously.
This is a local geometric leaf of GM.6b. It does not construct global relative cuts,
rounded collar fillings, or a movie marking.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]

/-- F l.711-713: transversality to the common surface `normal = 0` is rank four
of the joint framing/normal equation. Regularity of either map alone is insufficient. -/
def TransverseCommonSurface (S : SurfaceData W) (normal : W → E2) (x : W) : Prop :=
  Function.Surjective (mfderiv (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
    (fun y => (S.f y, normal y)) x)

/-- F l.711-713: at a transverse point a *single* chart straightens the complete
framed sheet while retaining the common-surface normal coordinates exactly. -/
theorem localDiffeomorph_commonSurface [IsManifold (𝓡 4) ∞ W] (S : SurfaceData W) (normal : W → E2)
    {U : Set W} (hU : IsOpen U) {x : W} (hx : x ∈ U)
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f U)
    (hn : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ normal U)
    (ht : TransverseCommonSurface S normal x) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞
      (fun y => (S.f y, normal y)) x := by
  obtain ⟨e, he⟩ := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
    (by simp : Module.finrank ℝ E4 = Module.finrank ℝ (E2 × E2))).2 ht
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (hf.prodMk hn) hU hx
    BoundarylessManifold.isInteriorPoint (by simp) he

/-- A single smooth coordinate chart retaining both the original framing and the
common surface normal coordinate. Sector choices are deliberately absent. -/
structure CommonSurfaceChart (S : SurfaceData W) (normal : W → E2) where
  /-- Simultaneous coordinates, not a separately chosen chart for each cap. -/
  coordinates : PartialDiffeomorph (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) W (E2 × E2) ∞
  /-- Equality of the complete defining maps throughout the chart source. -/
  read : EqOn (fun y => (S.f y, normal y)) coordinates coordinates.source

/-- F l.711-713: the transverse chart is constructed by the inverse function
theorem; its existence is not supplied as a pasting-compatibility hypothesis. -/
theorem exists_commonSurfaceChart [IsManifold (𝓡 4) ∞ W] (S : SurfaceData W) (normal : W → E2)
    {U : Set W} (hU : IsOpen U) {x : W} (hx : x ∈ U)
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f U)
    (hn : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ normal U)
    (ht : TransverseCommonSurface S normal x) :
    ∃ C : CommonSurfaceChart S normal,
      x ∈ C.coordinates.source ∧ C.coordinates.source ⊆ U := by
  exact let h := localDiffeomorph_commonSurface S normal hU hx hf hn ht
    ⟨⟨h.choose.restrOpen U hU, fun _ hy => by
        simpa only [PartialDiffeomorph.coe_restrOpen] using
          h.choose_spec.2 ((PartialDiffeomorph.restrOpen_source h.choose hU ▸ hy).1)⟩,
      by simpa only [PartialDiffeomorph.restrOpen_source] using
        (show x ∈ h.choose.source ∩ U from ⟨h.choose_spec.1, hx⟩),
      by simpa only [PartialDiffeomorph.restrOpen_source] using
        (inter_subset_right : h.choose.source ∩ U ⊆ U)⟩

/-- F l.700, 711-713: retaining the parameter in the inverse function theorem
constructs *jointly smooth* coordinates. Choosing inverses separately at each
parameter would not establish this statement. The source is boundaryless; protected
collars must be imposed separately on the cut functions. -/
theorem localDiffeomorph_parametric_commonSurface
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [IsManifold (𝓡 4) ∞ W]
    (f normal : P × W → E2) {U : Set (P × W)} (hU : IsOpen U)
    {z : P × W} (hz : z ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 4)) 𝓘(ℝ, E2) ∞ f U)
    (hn : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 4)) 𝓘(ℝ, E2) ∞ normal U)
    (ht : Function.Surjective (mfderiv (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
      (fun x => (f (z.1, x), normal (z.1, x))) z.2)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, P).prod (𝓡 4))
      (𝓘(ℝ, P).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (fun y => (y.1, (f y, normal y))) z := by
  exact TauCeti.isLocalDiffeomorphAt_fst_prodMk (hf.prodMk hn) hU hz
    BoundarylessManifold.isInteriorPoint (by simp)
    ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      (by simp : Module.finrank ℝ E4 = Module.finrank ℝ (E2 × E2))).2 ht)

namespace CommonSurfaceChart

variable {S : SurfaceData W} {normal : W → E2} (C : CommonSurfaceChart S normal)

/-- The inverse chart reads both original defining maps exactly. -/
theorem read_inverse {p : E2 × E2} (hp : p ∈ C.coordinates.target) :
    (S.f (C.coordinates.symm p), normal (C.coordinates.symm p)) = p := by
  exact (C.read (C.coordinates.toPartialEquiv.map_target hp)).trans
    (C.coordinates.toPartialEquiv.right_inv hp)

/-- F l.711-713: the ordered normal framing is unchanged, rather than merely
homotopic or inducing the same tangent kernel. -/
theorem framing_inverse {p : E2 × E2} (hp : p ∈ C.coordinates.target) :
    S.f (C.coordinates.symm p) = p.1 := by
  exact congrArg Prod.fst (C.read_inverse hp)

/-- Every face, sector and refinement in the common normal plane uses the same
second coordinate. This includes the common face itself, at normal coordinate zero. -/
theorem normal_inverse {p : E2 × E2} (hp : p ∈ C.coordinates.target) :
    normal (C.coordinates.symm p) = p.2 := by
  exact congrArg Prod.snd (C.read_inverse hp)

/-- A regular continuation (no input hole in this chart) identifies the actual
carrier in the inverse coordinates, including its restriction to every sector. -/
theorem inverse_mem_sector_iff {p : E2 × E2} (hp : p ∈ C.coordinates.target)
    (hcarrier : ∀ x ∈ C.coordinates.source, x ∈ S.carrier ↔ S.f x = 0)
    (sector : Set E2) :
    (C.coordinates.symm p ∈ S.carrier ∧ normal (C.coordinates.symm p) ∈ sector) ↔
      p.1 = 0 ∧ p.2 ∈ sector := by
  rw [hcarrier (C.coordinates.symm p) (C.coordinates.toPartialEquiv.map_target hp),
    C.framing_inverse hp, C.normal_inverse hp]

/-- The actual portion of the original carrier in a normal sector of this chart.
It retains `S.f` as defining map. This is surface *data* with corners; no claim that
the unrounded restriction is a boundaryless framed surface is made. -/
def trace (sector : Set E2) : SurfaceData W where
  carrier := {x | x ∈ C.coordinates.source ∧ x ∈ S.carrier ∧ normal x ∈ sector}
  f := S.f

/-- All sector restrictions retain the identical full framed germ. -/
@[simp] theorem trace_f (sector : Set E2) : (C.trace sector).f = S.f := rfl

/-- In the one common chart, each actual sector trace is precisely the zero sheet
restricted to that sector. The same formula includes the shared radial faces. -/
theorem image_trace (sector : Set E2)
    (hcarrier : ∀ x ∈ C.coordinates.source, x ∈ S.carrier ↔ S.f x = 0) :
    C.coordinates '' (C.trace sector).carrier =
      {p | p ∈ C.coordinates.target ∧ p.1 = 0 ∧ p.2 ∈ sector} := by
  rw [C.coordinates.toPartialEquiv.image_eq_target_inter_inv_preimage
    (show (C.trace sector).carrier ⊆ C.coordinates.source from fun _ hx => hx.1)]
  exact Set.ext fun p => and_congr_right fun hp =>
    (and_iff_right (C.coordinates.toPartialEquiv.map_target hp)).trans
      (C.inverse_mem_sector_iff hp hcarrier sector)

/-- The geometric union of two restrictions is the restriction to their normal
sector union, with the defining map unchanged on their shared face. -/
theorem trace_union_carrier (A B : Set E2) :
    (C.trace (A ∪ B)).carrier = (C.trace A).carrier ∪ (C.trace B).carrier := by
  exact Set.ext fun x => by
    simp only [trace, mem_ofPred_eq, mem_union, and_or_left]

/-- F l.711-713: both parenthesizations use exactly the same local carrier AND
ordered defining germ. This is local reassociation of the transverse trace, not
a comparison of arbitrary choices of global rounded collar fillings. -/
theorem trace_threeCaps (A B D : Set E2) :
    C.trace ((A ∪ B) ∪ D) = C.trace (A ∪ (B ∪ D)) := by
  exact congrArg C.trace (union_assoc A B D)

/-- Subdivision of a sector does not change its geometric trace. -/
theorem trace_iUnion_carrier {ι : Type*} (A : ι → Set E2) :
    (C.trace (⋃ i, A i)).carrier = ⋃ i, (C.trace (A i)).carrier := by
  exact Set.ext fun x => by
    simp only [trace, mem_ofPred_eq, mem_iUnion, exists_and_left]

/-- Disjoint sector interiors give disjoint sheet interiors in the same chart. -/
theorem disjoint_trace {A B : Set E2} (hd : Disjoint A B) :
    Disjoint (C.trace A).carrier (C.trace B).carrier := by
  exact (hd.preimage normal).mono (fun _ hx => hx.2.2) (fun _ hx => hx.2.2)

/-- Within this chart the common surface and the sheet have at most one common
point, since their four defining coordinates form a local diffeomorphism. -/
theorem commonPoint_unique {x y : W} (hx : x ∈ C.coordinates.source)
    (hy : y ∈ C.coordinates.source) (hfx : S.f x = 0) (hfy : S.f y = 0)
    (hnx : normal x = 0) (hny : normal y = 0) : x = y := by
  exact C.coordinates.toPartialEquiv.injOn hx hy
    ((C.read hx).symm.trans ((Prod.ext (hfx.trans hfy.symm) (hnx.trans hny.symm)).trans
      (C.read hy)))

/-- The common point is isolated in the actual surface/common-face intersection. -/
theorem isolated_commonPoint (hzero : ∀ y ∈ S.carrier, S.f y = 0)
    {x : W} (hx : x ∈ C.coordinates.source) (hxs : x ∈ S.carrier)
    (hxn : normal x = 0) :
    C.coordinates.source ∩ {y | y ∈ S.carrier ∧ normal y = 0} = {x} := by
  exact Set.ext fun y => ⟨fun hy => mem_singleton_iff.mpr
    (C.commonPoint_unique hy.1 hx (hzero y hy.2.1) (hzero x hxs) hy.2.2 hxn),
    fun hy => (mem_singleton_iff.mp hy).symm ▸ ⟨hx, hxs, hxn⟩⟩

end CommonSurfaceChart

/-- F l.711: a compact transverse intersection of a filling with the common
surface has finitely many points. Smoothness of the defining map is needed only
near the carrier, as in the original framed-germ definition. -/
theorem finite_commonSurface_intersection [IsManifold (𝓡 4) ∞ W]
    (S : SurfaceData W) {hole : Set W} (hS : IsFramedSurface S hole)
    (normal : W → E2) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    (hc : IsCompact {x | x ∈ S.carrier ∧ normal x = 0})
    (ht : ∀ x ∈ S.carrier, normal x = 0 → TransverseCommonSurface S normal x) :
    {x | x ∈ S.carrier ∧ normal x = 0}.Finite := by
  apply hc.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨U, hU, hSU, hgood⟩ := hS.exists_open_germ
  obtain ⟨C, hxC, _⟩ := exists_commonSurfaceChart S normal hU (hSU hx.1)
    (fun y hy => (hgood y hy).1.contMDiffWithinAt) hn.contMDiffOn (ht x hx.1 hx.2)
  exact ⟨C.coordinates.source, C.coordinates.open_source,
    C.isolated_commonPoint hS.f_eq_zero hxC hx.1 hx.2⟩

end ExoticS4.Movie
