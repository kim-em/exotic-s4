/-
Gluing open subsets of a vector space along a partial homeomorphism of the ambient space.
-/
module

public import ExoticS4.Paper.Manifold.OpenGlue

/-!
# Gluing maps between open subsets of a vector space

The blocks from which `O°` is glued are open subsets of `ℂ²`, and the gluing maps are given by
formulas on `ℂ²`. This file turns an open partial homeomorphism `E` of an ambient space `V`,
with source inside an open set `A` and target inside an open set `B`, into an open partial
homeomorphism `Opens.restr E A B` between the subtypes `A` and `B`, to which `OpenGlue` applies,
and transfers smoothness. It also gives the criterion used for the Hausdorff property of every
gluing of blocks over a common base.

## Main declarations

* `ExoticS4.Opens.restr`: the open partial homeomorphism between two open subsets induced by an
  ambient one.
* `ExoticS4.Opens.contMDiffOn_restr`, `contMDiffOn_restr_symm`: it is `C^n` when the ambient map
  and its inverse are.
* `ExoticS4.OpenGlue.isClosed_graph_of_proj`: if the two pieces project to a common Hausdorff
  space, the gluing map commutes with the projections, and two points with the same projection
  are always in the glued region, then the graph of the gluing map is closed. With
  `OpenGlue.t2Space` this shows that gluing two bundle charts along a fiberwise map over the
  overlap of their bases gives a Hausdorff space.
-/

@[expose] public section

open Set Topology Function
open scoped Manifold ContDiff

namespace ExoticS4

namespace OpenGlue

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The graph of a gluing map is closed when the pieces project compatibly to a Hausdorff space
`S` and any two points over the same point of `S` lie in the glued region. -/
theorem isClosed_graph_of_proj [T2Space N] {S : Type*} [TopologicalSpace S] [T2Space S]
    {e : OpenPartialHomeomorph M N} {π₁ : M → S} {π₂ : N → S} (h₁ : Continuous π₁)
    (h₂ : Continuous π₂) (hπ : ∀ x ∈ e.source, π₂ (e x) = π₁ x)
    (hsrc : ∀ x y, π₁ x = π₂ y → x ∈ e.source) : IsClosed (graph e) := by
  have h : (graph e)ᶜ = {p : M × N | π₁ p.1 ≠ π₂ p.2} ∪ {p | p.1 ∈ e.source ∧ e p.1 ≠ p.2} := by
    ext ⟨x, y⟩
    simp only [graph, mem_compl_iff, mem_ofPred_eq, not_and, mem_union]
    constructor
    · intro hxy
      by_cases hp : π₁ x = π₂ y
      · exact .inr ⟨hsrc x y hp, hxy (hsrc x y hp)⟩
      · exact .inl hp
    · rintro (hp | ⟨-, hne⟩) hx
      · exact fun he ↦ hp (by rw [← he, hπ x hx])
      · exact hne
  rw [← isOpen_compl_iff, h]
  refine (isOpen_ne_fun (h₁.comp continuous_fst) (h₂.comp continuous_snd)).union ?_
  have hs : IsOpen {p : M × N | p.1 ∈ e.source} := e.open_source.preimage continuous_fst
  have hc : ContinuousOn (fun p : M × N ↦ e p.1) {p : M × N | p.1 ∈ e.source} :=
    e.continuousOn.comp continuous_fst.continuousOn fun _ hp ↦ hp
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ ⟨hx, hne⟩
  have hcx : ContinuousAt (fun p : M × N ↦ (e p.1, p.2)) (x, y) :=
    (hc.continuousAt (hs.mem_nhds hx)).prodMk continuous_snd.continuousAt
  filter_upwards [hs.mem_nhds hx,
    hcx.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with p hp hp'
  exact ⟨hp, hp'⟩

end OpenGlue

namespace Opens

variable {V : Type*} [TopologicalSpace V]

open Classical in
/-- The open partial homeomorphism between open subsets `A` and `B` of `V` induced by an open
partial homeomorphism of `V` with source in `A` and target in `B`. -/
noncomputable def restr (E : OpenPartialHomeomorph V V) (A B : TopologicalSpace.Opens V)
    [Nonempty A] [Nonempty B] (hA : E.source ⊆ A) (hB : E.target ⊆ B) :
    OpenPartialHomeomorph A B where
  toFun x := if h : E x ∈ B then ⟨E x, h⟩ else Classical.arbitrary B
  invFun y := if h : E.symm y ∈ A then ⟨E.symm y, h⟩ else Classical.arbitrary A
  source := {x | (x : V) ∈ E.source}
  target := {y | (y : V) ∈ E.target}
  map_source' x hx := by
    have h : E x ∈ B := hB (E.map_source hx)
    simpa [h] using E.map_source hx
  map_target' y hy := by
    have h : E.symm y ∈ A := hA (E.map_target hy)
    simpa [h] using E.map_target hy
  left_inv' x hx := by
    have h : E x ∈ B := hB (E.map_source hx)
    simp [h, E.left_inv hx]
  right_inv' y hy := by
    have h : E.symm y ∈ A := hA (E.map_target hy)
    simp [h, E.right_inv hy]
  open_source := E.open_source.preimage continuous_subtypeVal
  open_target := E.open_target.preimage continuous_subtypeVal
  continuousOn_toFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (E.continuousOn.comp continuous_subtypeVal.continuousOn fun _ hx ↦ hx).congr ?_
    intro x hx
    have h : E x ∈ B := hB (E.map_source hx)
    simp [h]
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine (E.symm.continuousOn.comp continuous_subtypeVal.continuousOn fun _ hy ↦ hy).congr ?_
    intro y hy
    have h : E.symm y ∈ A := hA (E.map_target hy)
    simp [h]

variable {E : OpenPartialHomeomorph V V} {A B : TopologicalSpace.Opens V} [Nonempty A]
  [Nonempty B] {hA : E.source ⊆ A} {hB : E.target ⊆ B}

@[simp]
theorem mem_restr_source {x : A} : x ∈ (restr E A B hA hB).source ↔ (x : V) ∈ E.source := Iff.rfl

@[simp]
theorem mem_restr_target {y : B} : y ∈ (restr E A B hA hB).target ↔ (y : V) ∈ E.target := Iff.rfl

open Classical in
theorem restr_apply {x : A} (hx : (x : V) ∈ E.source) : (restr E A B hA hB x : V) = E x := by
  have h : E x ∈ B := hB (E.map_source hx)
  change ((if h : E x ∈ B then ⟨E x, h⟩ else Classical.arbitrary B : B) : V) = E x
  simp [h]

open Classical in
theorem restr_symm_apply {y : B} (hy : (y : V) ∈ E.target) :
    ((restr E A B hA hB).symm y : V) = E.symm y := by
  have h : E.symm y ∈ A := hA (E.map_target hy)
  change ((if h : E.symm y ∈ A then ⟨E.symm y, h⟩ else Classical.arbitrary A : A) : V) = E.symm y
  simp [h]

end Opens

namespace Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : OpenPartialHomeomorph V V}
  {A B : TopologicalSpace.Opens V} [Nonempty A] [Nonempty B] {hA : E.source ⊆ A}
  {hB : E.target ⊆ B} {n : ℕ∞ω}

/-- The induced map between open subsets is `C^n` when the ambient map is. -/
theorem contMDiffOn_restr (h : ContDiffOn ℝ n E E.source) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) n (restr E A B hA hB) (restr E A B hA hB).source := by
  intro x hx
  refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 ?_
  have h' : ContMDiffWithinAt 𝓘(ℝ, V) 𝓘(ℝ, V) n (E ∘ (Subtype.val : A → V))
      (restr E A B hA hB).source x :=
    (h.contMDiffOn x hx).comp x (contMDiff_subtypeVal _).contMDiffWithinAt fun _ hy ↦ hy
  exact h'.congr (fun y hy ↦ restr_apply hy) (restr_apply hx)

/-- The inverse of the induced map between open subsets is `C^n` when the ambient inverse is. -/
theorem contMDiffOn_restr_symm (h : ContDiffOn ℝ n E.symm E.target) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) n (restr E A B hA hB).symm (restr E A B hA hB).target := by
  intro y hy
  refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 ?_
  have h' : ContMDiffWithinAt 𝓘(ℝ, V) 𝓘(ℝ, V) n (E.symm ∘ (Subtype.val : B → V))
      (restr E A B hA hB).target y :=
    (h.contMDiffOn y hy).comp y (contMDiff_subtypeVal _).contMDiffWithinAt fun _ hz ↦ hz
  exact h'.congr (fun z hz ↦ restr_symm_apply hz) (restr_symm_apply hy)

end Opens

end ExoticS4
