/-
Paper X, Lemma 11.4 and Section 11.6: the perverse bounds on the cone of a map to a simple and
on the fiber of a map between two objects of the heart, from Propositions 7.2 and 7.3.
-/
module

public import ExoticS4.Paper.Heart.Statement
public import ExoticS4.Lib.Homological.DGCat.ConeComposition

/-!
# The triangles of Lemma X:11.4 and Section X:11.6, from the heart

Lemma X:11.4 (X 6983–6984) and Section X:11.6 (X 7556–7565) use Propositions X:7.2 and X:7.3
through two bounds on a triangle in the page category.

* "there is a triangle `(L(r) ⊠ P)⟨b⟩ → W → U` with `U` in perverse degrees at least `s`"
  (X 6983–6984), where the stack `W` is in the heart shifted by `b`.
* "The fiber of a map between these two heart objects has perverse cohomology only in degrees
  zero and one." (X 7562–7563.)

The page estimate reads a link through `Hom(-, vacuum)` after reflection (`vacuumHom` in
`PageEstimate/MarkedHom.lean`), so both statements are proved here in their reflected form,
for precomposition. For a closed `u : X → Y` of bidegree `(0, 0)` the map of representable
left modules `Hom(Y, -) → Hom(X, -)` is `(C.yoneda X).ofElement Y u`, and its cone is the
module represented by the fiber of `u`. Its value on a simple `L μ` is the complex of maps
from the fiber to `L μ`.

* `GComplex.cone_cohGE_of_bounds`: a cone of `A → B` with `A` in `δ ≥ n + 1` and `B` in
  `δ ≥ n` is in `δ ≥ n`.
* `DGCat.cone_ofElement_cohGE`: if maps from `X` to the simples are in `δ ≥ n` and maps from
  `Y` in `δ ≥ n + 1`, the fiber of `u` has maps to the simples in `δ ≥ n`.
* `DGCat.SimpleLabels.cone_to_simple_cohGE`: **the bound of Lemma X:11.4.** If `X` has maps
  to the simples in `δ ≥ 0` and `p : X → L ν` has a nonzero class, the fiber of `p` has maps
  to the simples in `δ ≥ 0`. Proposition X:7.2(2) enters twice: reduced maps between simples
  are in `δ ≥ 1`, and the endomorphisms of `δ = 0` of `L ν` are scalars, so they are detected
  by `p`.
* `DGCat.ExactStacking.cone_stack_to_simple_cohGE`: the same for a stack, which is in the
  heart by Proposition X:7.3.
* `DGCat.ExactStacking.cone_stack_stack_cohGE`: the bound of X 7562–7563 for a map between
  two stacks: the fiber has maps to the simples in `δ ≥ -1`.

Nothing is assumed about the existence of `p`: finding the simple of highest weight in the
socle of the lowest quantum layer is the body of the proof of Lemma X:11.4 (X 6988–7067).
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- The cone of a map from a complex in `δ ≥ n + 1` to a complex in `δ ≥ n` is in `δ ≥ n`. -/
theorem cone_cohGE_of_bounds (f : Hom A B) {n : ℤ} (hA : A.CohGE (n + 1)) (hB : B.CohGE n) :
    (cone f).CohGE n := by
  refine f.cone_cohGE_of_exact (fun m hm η hη => ⟨0, zero_mem _, ?_⟩) fun m hm ξ hξ _ => ?_
  · rw [hB m hm, Submodule.mem_bot] at hη
    rw [map_zero, hη]
  · rw [hA m (by omega), Submodule.mem_bot] at hξ
    exact hξ

end GComplex

namespace DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- The fiber of `u : X → Y` has maps to the simples in `δ ≥ n` when `X` has them in `δ ≥ n`
and `Y` in `δ ≥ n + 1`. -/
theorem cone_ofElement_cohGE {ι : Type} (L : ι → C.Obj) {X Y : C.Obj} (u : (C.Hom X Y).V)
    (hu : (C.Hom X Y).d u = 0) (hdeg : u ∈ (C.Hom X Y).deg 0 0) {n : ℤ}
    (hX : ∀ μ, (C.Hom X (L μ)).CohGE n) (hY : ∀ μ, (C.Hom Y (L μ)).CohGE (n + 1)) (μ : ι) :
    ((LeftModule.cone ((C.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE n :=
  GComplex.cone_cohGE_of_bounds _ (hY μ) (hX μ)

/-- Precomposition with `p` sends the identity class to the class of `p`. -/
theorem ofElement_mapH_id {X Y : C.Obj} (p : (C.Hom X Y).V) (hp : (C.Hom X Y).d p = 0)
    (hdeg : p ∈ (C.Hom X Y).deg 0 0) :
    (((C.yoneda X).ofElement Y p hp hdeg).app Y).mapH ((C.Hom Y Y).cls (C.id Y) (C.id_closed Y)) =
      (C.Hom X Y).cls p hp := by
  rw [GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (C.id_comp X Y p)

/-- **The bound of Lemma X:11.4** (X 6983–6984), reflected. If `X` has maps to the simples in
`δ ≥ 0` and `p : X → L ν` has a nonzero class, the fiber of `p` has maps to the simples in
`δ ≥ 0`. -/
theorem SimpleLabels.cone_to_simple_cohGE {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
    {X : C.Obj} (hX : ∀ μ, (C.Hom X (L μ)).CohGE 0) {ν : ι} (p : (C.Hom X (L ν)).V)
    (hp : (C.Hom X (L ν)).d p = 0) (hdeg : p ∈ (C.Hom X (L ν)).deg 0 0)
    (hne : (C.Hom X (L ν)).cls p hp ≠ 0) (μ : ι) :
    ((LeftModule.cone ((C.yoneda X).ofElement (L ν) p hp hdeg)).obj (L μ)).CohGE 0 := by
  refine GComplex.Hom.cone_cohGE_of_exact _ (fun m hm η hη => ⟨0, zero_mem _, ?_⟩)
    fun m hm ξ hξ h0 => ?_
  · rw [hX μ m hm, Submodule.mem_bot] at hη
    rw [map_zero, hη]
  · by_cases hm0 : m = 0
    · subst hm0
      by_cases hνμ : ν = μ
      · subst hνμ
        obtain ⟨c, rfl⟩ := S.exists_smul_id ν hξ
        rw [map_smul, ofElement_mapH_id] at h0
        rcases smul_eq_zero.mp h0 with hc | hc
        · rw [hc, zero_smul]
        · exact absurd hc hne
      · rw [S.Hδ_zero_eq_bot hνμ, Submodule.mem_bot] at hξ
        exact hξ
    · rw [S.lower ν μ m (by omega), Submodule.mem_bot] at hξ
      exact hξ

/-- The bound of Lemma X:11.4 for a stack: by Proposition X:7.3 the stack is in the heart. -/
theorem ExactStacking.cone_stack_to_simple_cohGE {ι γ : Type} {L : ι → C.Obj}
    {stack : γ → ι → C.Obj} (E : C.ExactStacking L stack) (g : γ) (μ₀ : ι) {ν : ι}
    (p : (C.Hom (stack g μ₀) (L ν)).V) (hp : (C.Hom (stack g μ₀) (L ν)).d p = 0)
    (hdeg : p ∈ (C.Hom (stack g μ₀) (L ν)).deg 0 0)
    (hne : (C.Hom (stack g μ₀) (L ν)).cls p hp ≠ 0) (μ : ι) :
    ((LeftModule.cone ((C.yoneda (stack g μ₀)).ofElement (L ν) p hp hdeg)).obj (L μ)).CohGE 0 :=
  E.simples.cone_to_simple_cohGE (E.stack_inHeart g μ₀).to_simple p hp hdeg hne μ

/-- The fiber of a map between two stacks (X 7562–7563): "The fiber of a map between these two
heart objects has perverse cohomology only in degrees zero and one." In the reflected form,
maps from the fiber to the simples are in `δ ≥ -1`. -/
theorem ExactStacking.cone_stack_stack_cohGE {ι γ : Type} {L : ι → C.Obj}
    {stack : γ → ι → C.Obj} (E : C.ExactStacking L stack) (g g' : γ) (μ₀ μ₀' : ι)
    (u : (C.Hom (stack g μ₀) (stack g' μ₀')).V)
    (hu : (C.Hom (stack g μ₀) (stack g' μ₀')).d u = 0)
    (hdeg : u ∈ (C.Hom (stack g μ₀) (stack g' μ₀')).deg 0 0) (μ : ι) :
    ((LeftModule.cone ((C.yoneda (stack g μ₀)).ofElement (stack g' μ₀') u hu hdeg)).obj
      (L μ)).CohGE (-1) :=
  cone_ofElement_cohGE L u hu hdeg (fun μ => ((E.stack_inHeart g μ₀).to_simple μ).mono (by omega))
    (fun μ => by simpa using (E.stack_inHeart g' μ₀').to_simple μ) μ

end DGCat

end ExoticS4
