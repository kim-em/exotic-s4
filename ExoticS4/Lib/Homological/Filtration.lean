/-
Exhaustive increasing filtrations of bigraded complexes, and natural quasi-isomorphisms of dg
functors.
-/
module

public import ExoticS4.Lib.Homological.Survival

/-!
# Filtrations and natural quasi-isomorphisms

Paper X argues several times by "exhaustive increasing filtrations" whose layers have a lower
bound in `δ`: the two filtrations of the disk comparison (Proposition 8.3, Corollary 8.4,
X l.5155-5405), and the normalized bar skeleta in the proof of Theorem 10.6 (X l.6421-6447:
"Nonnegativity of the layers proves both bounds on `N`. It also makes the maps on `H_δ^0` from
one bar skeleton to the next injective").

* `GComplex.Filtration A`: stages, transition maps and maps to `A`, exhaustive and separated on
  cohomology. The layers are the cones of the transition maps.
* `GComplex.Filtration.cohGE`: a lower bound on the first stage and on all layers gives the
  bound on `A`.
* `GComplex.Filtration.incl_zero_injective`: a lower bound `d` on the layers makes
  `H_δ^d(stage 0) → H_δ^d(A)` injective.
* `GComplex.Filtered`, `GComplex.DoubleFiltered`: `A` has a filtration (a filtration whose
  layers are filtered) with prescribed layers up to quasi-isomorphism.
* `DGCat.DGFunctor.NatQuasiIso F G`: a natural transformation `F ⇒ G` of dg functors that is
  invertible on cohomology; `DGFunctor.IsStrict.of_natQuasiIso` transports strictness.

## Status of the proofs

Proved here from the two statements `GComplex.cohGE_of_cone` and
`GComplex.injective_of_cone_cohGE` about the long exact sequence of a cone, which are `sorry`
(node `H.15` of `PLAN.md`), and from `DGFunctor.IsStrict.of_natQuasiIso` (node `H.14`), also
`sorry`. The docstrings give the arguments.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- A lower bound can be weakened. -/
theorem CohGE.mono {n m : ℤ} (h : A.CohGE n) (hm : m ≤ n) : A.CohGE m :=
  fun j hj => h j (lt_of_lt_of_le hj hm)

/-- **Node H.15, exactness at `H(B)`.** For `φ : A → B`, the long exact sequence
`H^m(A) → H^m(B) → H^m(cone φ)` shows that a lower bound on `A` and on `cone φ` gives the same
bound on `B`.

Proof: let `b` be a cocycle of bidegree `(h, q)`, `h + q < n`. Then `(0, b)` is a cocycle of
`cone φ` of the same bidegree, so `(0, b) = d(a', b') = (-d a', φ a' + d b')`: `a'` is a
cocycle and `[b] = φ[a']`. By `Hom.exists_mem_Hδ_of_mapH_mem` the class `[a']` can be taken in
`H_δ^{h+q}(A) = 0`. -/
theorem cohGE_of_cone (φ : Hom A B) {n : ℤ} (hA : A.CohGE n) (hC : (cone φ).CohGE n) :
    B.CohGE n := by
  sorry

/-- **Node H.15, exactness at `H(A)`.** For `φ : A → B`, the long exact sequence
`H^{d-1}(cone φ) → H^d(A) → H^d(B)` shows that `φ` is injective on `H_δ^d(A)` when
`cone φ` is in `δ ≥ d`.

Proof: by the projections `HProj` it is enough to treat a cocycle `a` of bidegree `(h, q)`,
`h + q = d`, with `φ a = d b`; `b` may be taken of bidegree `(h - 1, q)`. Then `(a, -b)` is a
cocycle of `cone φ` of bidegree `(h - 1, q)`, hence a coboundary `d(a'', b'')`, and
`a = -d a''`. -/
theorem injective_of_cone_cohGE (φ : Hom A B) {d : ℤ} (hC : (cone φ).CohGE d)
    (ξ : A.H) (hξ : ξ ∈ A.Hδ d) (h0 : φ.mapH ξ = 0) : ξ = 0 := by
  sorry

/-- The iterated transition map on cohomology, `H(stage n) → H(stage (n + m))`, of a sequence
of complexes and chain maps. -/
noncomputable def transH (stage : ℕ → GComplex k) (next : ∀ n, Hom (stage n) (stage (n + 1)))
    (n : ℕ) : ∀ m : ℕ, (stage n).H →ₗ[k] (stage (n + m)).H
  | 0 => LinearMap.id
  | m + 1 => (next (n + m)).mapH ∘ₗ transH stage next n m

/-- **An exhaustive increasing filtration** of a complex, in homotopy-invariant form: a
sequence of stages with transition maps and compatible maps to `A`, such that on cohomology
`A` is the colimit of the stages. -/
structure Filtration (A : GComplex k) where
  /-- The stages. -/
  stage : ℕ → GComplex k
  /-- The transition maps. -/
  next : ∀ n, Hom (stage n) (stage (n + 1))
  /-- The maps to the total complex. -/
  incl : ∀ n, Hom (stage n) A
  incl_next : ∀ n x, (incl (n + 1)).f ((next n).f x) = (incl n).f x
  /-- Exhaustive: every class comes from some stage. -/
  exhaustive : ∀ ξ : A.H, ∃ n η, (incl n).mapH η = ξ
  /-- A class of a stage that dies in `A` dies in a later stage. -/
  separated : ∀ n (η : (stage n).H), (incl n).mapH η = 0 → ∃ m, transH stage next n m η = 0

namespace Filtration

variable (F : Filtration A)

/-- The iterated transition map on cohomology, `H(stage n) → H(stage (n + m))`. -/
noncomputable abbrev trans (n m : ℕ) : (F.stage n).H →ₗ[k] (F.stage (n + m)).H :=
  transH F.stage F.next n m

/-- Every stage has the lower bound of the first stage and the layers. -/
theorem stage_cohGE {d : ℤ} (h0 : (F.stage 0).CohGE d)
    (hl : ∀ n, (cone (F.next n)).CohGE d) : ∀ n, (F.stage n).CohGE d
  | 0 => h0
  | n + 1 => cohGE_of_cone (F.next n) (stage_cohGE h0 hl n) (hl n)

/-- **A lower bound on the layers gives the bound on the total complex.** -/
theorem cohGE {d : ℤ} (h0 : (F.stage 0).CohGE d) (hl : ∀ n, (cone (F.next n)).CohGE d) :
    A.CohGE d := by
  intro m hm
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨n, η, rfl⟩ := F.exhaustive ξ
  obtain ⟨η', hη', h⟩ := (F.incl n).exists_mem_Hδ_of_mapH_mem hξ
  rw [F.stage_cohGE h0 hl n m hm, Submodule.mem_bot] at hη'
  rw [Submodule.mem_bot, ← h, hη', map_zero]

/-- The iterated transition maps preserve the diagonal degree. -/
theorem trans_mem_Hδ (n : ℕ) {d : ℤ} {η : (F.stage n).H} (hη : η ∈ (F.stage n).Hδ d) :
    ∀ m, F.trans n m η ∈ (F.stage (n + m)).Hδ d
  | 0 => hη
  | m + 1 => (F.next (n + m)).mapH_mem_Hδ (trans_mem_Hδ n hη m)

/-- **The first stage injects in the lowest degree** (X l.6446-6447: nonnegativity of the
layers "makes the maps on `H_δ^0` from one bar skeleton to the next injective"). -/
theorem incl_zero_injective {d : ℤ} (hl : ∀ n, (cone (F.next n)).CohGE d)
    (η : (F.stage 0).H) (hη : η ∈ (F.stage 0).Hδ d) (h0 : (F.incl 0).mapH η = 0) : η = 0 := by
  obtain ⟨m, hm⟩ := F.separated 0 η h0
  induction m with
  | zero => exact hm
  | succ m ih =>
    exact ih (injective_of_cone_cohGE (F.next (0 + m)) (hl (0 + m)) _
      (F.trans_mem_Hδ 0 hη m) hm)

end Filtration

/-- `A` has an exhaustive increasing filtration whose first stage is `g 0` and whose `n`-th
layer is `g (n + 1)`, up to quasi-isomorphism. -/
def Filtered (A : GComplex k) (g : ℕ → GComplex k) : Prop :=
  ∃ F : Filtration A, QuasiIsomorphic (g 0) (F.stage 0) ∧
    ∀ n, QuasiIsomorphic (g (n + 1)) (cone (F.next n))

/-- `A` has an exhaustive increasing filtration whose associated graded pieces have exhaustive
increasing filtrations with layers `g p n` (X l.5155-5160: "we first filter by the number `p`
... We then filter the associated graded by the total cohomological degree `n`"). -/
def DoubleFiltered (A : GComplex k) (g : ℕ → ℕ → GComplex k) : Prop :=
  ∃ F : Filtration A, Filtered (F.stage 0) (g 0) ∧ ∀ p, Filtered (cone (F.next p)) (g (p + 1))

theorem Filtered.cohGE {g : ℕ → GComplex k} (h : Filtered A g) {d : ℤ}
    (hg : ∀ n, (g n).CohGE d) : A.CohGE d := by
  obtain ⟨F, h0, hl⟩ := h
  exact F.cohGE (CohGE.of_quasiIsomorphic h0 (hg 0))
    (fun n => CohGE.of_quasiIsomorphic (hl n) (hg (n + 1)))

theorem DoubleFiltered.cohGE {g : ℕ → ℕ → GComplex k} (h : DoubleFiltered A g) {d : ℤ}
    (hg : ∀ p n, (g p n).CohGE d) : A.CohGE d := by
  obtain ⟨F, h0, hl⟩ := h
  exact F.cohGE (h0.cohGE (hg 0)) (fun p => (hl p).cohGE (hg (p + 1)))

end GComplex

namespace DGCat

variable {k : Type} [Field k] {C D : DGCat k}

namespace DGFunctor

/-- **A natural quasi-isomorphism** `F ⇒ G` of dg functors: closed components `η a : F a → G a`
of bidegree `(0, 0)`, strictly natural, each with an inverse up to homotopy.

This is the form in which a diagram of algebra maps commutes when the two composites are
identified by a comparison rather than equal: "These placements identify the algebra maps with
their balancing comparisons" (X l.8000-8001). -/
structure NatQuasiIso (F G : DGFunctor C D) where
  /-- The components. -/
  η : ∀ a, (D.Hom (F.obj a) (G.obj a)).V
  η_closed : ∀ a, (D.Hom (F.obj a) (G.obj a)).d (η a) = 0
  η_deg : ∀ a, η a ∈ (D.Hom (F.obj a) (G.obj a)).deg 0 0
  natural : ∀ a b (f : (C.Hom a b).V),
    (D.comp (F.obj a) (F.obj b) (G.obj b)).f (η b ⊗ₜ (F.map a b).f f) =
      (D.comp (F.obj a) (G.obj a) (G.obj b)).f ((G.map a b).f f ⊗ₜ η a)
  /-- The homotopy inverses. -/
  θ : ∀ a, (D.Hom (G.obj a) (F.obj a)).V
  θ_closed : ∀ a, (D.Hom (G.obj a) (F.obj a)).d (θ a) = 0
  θ_deg : ∀ a, θ a ∈ (D.Hom (G.obj a) (F.obj a)).deg 0 0
  θ_η : ∀ a, ∃ z, (D.comp (F.obj a) (G.obj a) (F.obj a)).f (θ a ⊗ₜ η a) =
    D.id (F.obj a) + (D.Hom (F.obj a) (F.obj a)).d z
  η_θ : ∀ a, ∃ z, (D.comp (G.obj a) (F.obj a) (G.obj a)).f (η a ⊗ₜ θ a) =
    D.id (G.obj a) + (D.Hom (G.obj a) (G.obj a)).d z

/-- The identity natural quasi-isomorphism: a strictly commuting diagram. -/
def NatQuasiIso.refl (F : DGFunctor C D) : NatQuasiIso F F where
  η a := D.id (F.obj a)
  η_closed a := D.id_closed _
  η_deg a := D.id_deg _
  natural a b f := by rw [D.id_comp, D.comp_id]
  θ a := D.id (F.obj a)
  θ_closed a := D.id_closed _
  θ_deg a := D.id_deg _
  θ_η a := ⟨0, by rw [D.id_comp, map_zero, add_zero]⟩
  η_θ a := ⟨0, by rw [D.id_comp, map_zero, add_zero]⟩

/-- An equality of dg functors gives a natural quasi-isomorphism. -/
def NatQuasiIso.ofEq {F G : DGFunctor C D} (h : F = G) : NatQuasiIso F G :=
  h ▸ NatQuasiIso.refl F

/-- **Node H.14: strictness is invariant under natural quasi-isomorphism.**

Proof: for `a : C`, post-composition with `η` and pre-composition with `η a` are maps of left
`C`-modules `Hom_D(F a, F -) → Hom_D(F a, G -) ← Hom_D(G a, G -)`, where `C` acts on the middle
term through `G`; both are objectwise quasi-isomorphisms because `η` is invertible up to
homotopy, and by naturality they commute with the maps from `Hom_C(a, -)`. So the left cofibres
of `F` and `G` at `a` are joined by a zigzag of objectwise quasi-isomorphisms, and relative
bounds are invariant under these (`LeftModule.HasRelativeBound.of_quasiIso`). The right
cofibres are treated in the same way. -/
theorem IsStrict.of_natQuasiIso {F G : DGFunctor C D} (η : NatQuasiIso F G) (hF : F.IsStrict) :
    G.IsStrict := by
  sorry

end DGFunctor

end DGCat

end ExoticS4
