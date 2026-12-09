/-
Paper F, proof of Theorem 6.1: convergence of the bar skeleta in each homological degree.
-/
module

public import ExoticS4.Lib.Homological.Filtration

/-!
# Convergence of skeletal filtrations in a fixed homological degree (F l.≈4063-4068)

The paragraph "Convergence and geometric representatives" of the proof of Theorem 6.1 of paper
F (F l.≈4063-4068) argues: the length-`p` quotient of the bar filtration has cohomology only in
`h ≤ -p`; "for fixed `h` its cohomology vanishes in both `h - 1` and `h` once `p > 1 - h`. The
maps between successive skeleta then induce isomorphisms in degree `h`. The finite filtration
in each degree computes the direct-sum realization."

This file proves the homological algebra of that paragraph for an exhaustive increasing
filtration `F : GComplex.Filtration A` (see `ExoticS4.Lib.Homological.Filtration`).

**Indexing.** `cone (F.next n)` is `stage n [1] ⊕ stage (n + 1)` (with `(cone φ)^{h,q} =
A^{h+1,q} ⊕ B^{h,q}`), the homotopy quotient `stage (n + 1) / stage n`. With stage `n` the
skeleton of bar length `≤ n`, this is the paper's length-`p` quotient for `p = n + 1`. The
paper's bound "cohomology only in `h ≤ -p`" is therefore the hypothesis
`(cone (F.next n)).CohHLE (-(n + 1))`, a bound on the homological degree `h` for every quantum
degree `q`, and the paper's condition `p > 1 - h` is `1 - h < n + 1`.

* `GComplex.eq_zero_of_mem_Hdeg_of_cone_Hdeg`, `GComplex.exists_mem_Hdeg_of_cone_Hdeg`:
  the long exact sequence `H^{h-1,q}(cone φ) → H^{h,q}(A) → H^{h,q}(B) → H^{h,q}(cone φ)`
  at `H^{h,q}(A)` and at `H^{h,q}(B)`, in a single bidegree.
* `GComplex.bijOn_mapH_Hdeg_of_cone`: if `H^{h-1,q}(cone φ) = H^{h,q}(cone φ) = 0`, then
  `φ` induces a bijection `H^{h,q}(A) → H^{h,q}(B)`.
* `GComplex.Filtration.next_bijOn_Hdeg`: the maps between successive skeleta are
  isomorphisms on `H^{h,q}` once `n + 1 > 1 - h` (F l.≈4065-4066).
* `GComplex.Filtration.incl_bijOn_Hdeg`: for exhaustive and separated filtrations, the map
  from the `n`-th stage to `A` is an isomorphism on `H^{h,q}` once `n + 1 > 1 - h`, so the
  cohomology of `A` in degree `(h, q)` is computed by a finite skeleton (F l.≈4066-4067).
* `GComplex.Filtration.HdegEquiv`: the resulting linear isomorphism.

**Scope.** Not formalized here: the normalized bar construction and its length filtration,
the bound "`E` is concentrated in `h ≤ 0`" from the proof of Lemma 6.5 that gives the layer
bounds, and the Tor computation of the single column (F l.≈4050-4062). The paper's statement
that the filtration in each degree is finite is replaced by the exhaustive and separated
properties of `GComplex.Filtration`, which is all the argument uses.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- The projection of cohomology to bidegree `(h, q)` fixes the classes of that bidegree. -/
theorem HProj_of_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- **Exactness of `H^{h-1,q}(cone φ) → H^{h,q}(A) → H^{h,q}(B)` at `H^{h,q}(A)`.** If
`H^{h-1,q}(cone φ) = 0`, then `φ` is injective on `H^{h,q}(A)`: for a cocycle `a` of bidegree
`(h, q)` with `φ a = d b`, `b` of bidegree `(h - 1, q)`, the pair `(a, -b)` is a cocycle of
`cone φ` of bidegree `(h - 1, q)`; if it is `d(a'', b'')`, then `a = d(-a'')`. This is the
single-bidegree form of `eq_zero_of_mem_Hdeg_of_cone`. -/
theorem eq_zero_of_mem_Hdeg_of_cone_Hdeg (φ : Hom A B) {h q : ℤ}
    (hC : (cone φ).Hdeg (h - 1) q = ⊥) {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q)
    (h0 : φ.mapH ξ = 0) : ξ = 0 := by
  obtain ⟨a, ha, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b₀, hb₀, hdb₀⟩ := B.exists_primitive_of_mem_deg (φ.deg_le h q hdeg) b hb
  have hc : (cone φ).d ((a, -b₀) : A.V × B.V) = 0 := by
    rw [cone_d_apply, ha, map_neg, hdb₀]
    simp
  have hmem : (cone φ).cls _ hc ∈ (cone φ).Hdeg (h - 1) q :=
    (cone φ).cls_mem_Hdeg hc ((mem_cone_deg φ).mpr ⟨by rwa [sub_add_cancel], neg_mem hb₀⟩)
  rw [hC, Submodule.mem_bot, cls_eq_zero_iff_exists] at hmem
  obtain ⟨⟨a'', b''⟩, he⟩ := hmem
  rw [cone_d_apply] at he
  have e1 := congrArg Prod.fst he
  simp only at e1
  exact (cls_eq_zero_iff_exists A a ha).mpr ⟨-a'', by rw [map_neg, e1]⟩

/-- **Exactness of `H^{h,q}(A) → H^{h,q}(B) → H^{h,q}(cone φ)` at `H^{h,q}(B)`.** If
`H^{h,q}(cone φ) = 0`, then every class of `H^{h,q}(B)` is the image of a class of
`H^{h,q}(A)`. -/
theorem exists_mem_Hdeg_of_cone_Hdeg (φ : Hom A B) {h q : ℤ}
    (hC : (cone φ).Hdeg h q = ⊥) {η : B.H} (hη : η ∈ B.Hdeg h q) :
    ∃ ξ ∈ A.Hdeg h q, φ.mapH ξ = η := by
  have hz : (coneIncl φ).mapH η = 0 := by
    have := (coneIncl φ).mapH_mem_Hdeg hη
    rwa [hC, Submodule.mem_bot] at this
  obtain ⟨ξ, hξ⟩ := exists_mapH_eq_of_coneIncl φ hz
  refine ⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ, ?_⟩
  rw [φ.mapH_HProj, hξ, B.HProj_of_mem_Hdeg hη]

/-- **A chain map whose cone has no cohomology in bidegrees `(h - 1, q)` and `(h, q)` is an
isomorphism on `H^{h,q}`.** -/
theorem bijOn_mapH_Hdeg_of_cone (φ : Hom A B) {h q : ℤ}
    (h₁ : (cone φ).Hdeg (h - 1) q = ⊥) (h₂ : (cone φ).Hdeg h q = ⊥) :
    Set.BijOn φ.mapH (A.Hdeg h q) (B.Hdeg h q) := by
  refine ⟨fun ξ hξ => φ.mapH_mem_Hdeg hξ, fun ξ hξ ξ' hξ' he => ?_,
    fun η hη => ?_⟩
  · refine sub_eq_zero.mp (eq_zero_of_mem_Hdeg_of_cone_Hdeg φ h₁
      (sub_mem hξ hξ') ?_)
    rw [map_sub, he, sub_self]
  · obtain ⟨ξ, hξ, rfl⟩ := exists_mem_Hdeg_of_cone_Hdeg φ h₂ hη
    exact ⟨ξ, hξ, rfl⟩

namespace Filtration

variable (F : Filtration A)

/-- **The maps between successive skeleta are isomorphisms in degree `h`** (F l.≈4065-4066).
If the layer `cone (F.next n)`, the length-`(n + 1)` quotient, has cohomology only in
homological degrees `≤ -(n + 1)`, and `n + 1 > 1 - h`, then it has no cohomology in degrees
`h - 1` and `h`, so `F.next n` induces a bijection `H^{h,q}(stage n) → H^{h,q}(stage (n + 1))`
for every `q`. -/
theorem next_bijOn_Hdeg {n : ℕ} (hl : (cone (F.next n)).CohHLE (-((n : ℤ) + 1))) {h : ℤ}
    (hn : 1 - h < (n : ℤ) + 1) (q : ℤ) :
    Set.BijOn (F.next n).mapH ((F.stage n).Hdeg h q) ((F.stage (n + 1)).Hdeg h q) :=
  bijOn_mapH_Hdeg_of_cone (F.next n) (hl (h - 1) q (by omega)) (hl h q (by omega))

/-- The map on cohomology to `A` is compatible with the transition maps. -/
theorem incl_mapH_next (n : ℕ) (ξ : (F.stage n).H) :
    (F.incl (n + 1)).mapH ((F.next n).mapH ξ) = (F.incl n).mapH ξ := by
  rw [← Hom.mapH_comp]
  exact Hom.mapH_congr (fun x => F.incl_next n x) ξ

/-- The map on cohomology to `A` is compatible with the iterated transition maps. -/
theorem incl_mapH_trans (n : ℕ) (ξ : (F.stage n).H) :
    ∀ m, (F.incl (n + m)).mapH (F.trans n m ξ) = (F.incl n).mapH ξ
  | 0 => rfl
  | m + 1 => (F.incl_mapH_next (n + m) (F.trans n m ξ)).trans (incl_mapH_trans n ξ m)

/-- The iterated transition maps preserve the bidegree. -/
theorem trans_mem_Hdeg (n : ℕ) {h q : ℤ} {ξ : (F.stage n).H} (hξ : ξ ∈ (F.stage n).Hdeg h q) :
    ∀ m, F.trans n m ξ ∈ (F.stage (n + m)).Hdeg h q
  | 0 => hξ
  | m + 1 => (F.next (n + m)).mapH_mem_Hdeg (trans_mem_Hdeg n hξ m)

/-- From stage `n` on, the iterated transition maps are injective on `H^{h,q}`, when the layers
satisfy the bounds of `next_bijOn_Hdeg` and `n + 1 > 1 - h`. -/
theorem eq_zero_of_trans_eq_zero (hl : ∀ n : ℕ, (cone (F.next n)).CohHLE (-((n : ℤ) + 1)))
    {n : ℕ} {h q : ℤ} (hn : 1 - h < (n : ℤ) + 1) :
    ∀ (m : ℕ) (ξ : (F.stage n).H), ξ ∈ (F.stage n).Hdeg h q → F.trans n m ξ = 0 → ξ = 0
  | 0, _, _, h0 => h0
  | m + 1, ξ, hξ, h0 => by
    refine eq_zero_of_trans_eq_zero hl hn m ξ hξ ?_
    refine (F.next_bijOn_Hdeg (hl (n + m)) (by push_cast; omega) q).injOn
      (F.trans_mem_Hdeg n hξ m) (zero_mem _) ?_
    rw [map_zero]
    exact h0

/-- From stage `n` on, every class of `H^{h,q}` of a later stage comes from stage `n` up to the
maps to `A`, when the layers satisfy the bounds of `next_bijOn_Hdeg` and `n + 1 > 1 - h`. -/
theorem exists_incl_mapH_eq (hl : ∀ n : ℕ, (cone (F.next n)).CohHLE (-((n : ℤ) + 1)))
    {n : ℕ} {h q : ℤ} (hn : 1 - h < (n : ℤ) + 1) :
    ∀ (m : ℕ) (η : (F.stage (n + m)).H), η ∈ (F.stage (n + m)).Hdeg h q →
      ∃ ξ ∈ (F.stage n).Hdeg h q, (F.incl n).mapH ξ = (F.incl (n + m)).mapH η
  | 0, η, hη => ⟨η, hη, rfl⟩
  | m + 1, η, hη => by
    obtain ⟨η', hη', rfl⟩ :=
      (F.next_bijOn_Hdeg (hl (n + m)) (by push_cast; omega) q).surjOn hη
    obtain ⟨ξ, hξ, he⟩ := exists_incl_mapH_eq hl hn m η' hη'
    exact ⟨ξ, hξ, he.trans (F.incl_mapH_next (n + m) η').symm⟩

/-- **A finite skeleton computes the cohomology in degree `h`** (F l.≈4066-4067). If every
layer `cone (F.next n)`, the length-`(n + 1)` quotient, has cohomology only in homological
degrees `≤ -(n + 1)`, then for `n + 1 > 1 - h` the map from the `n`-th stage to `A` induces a
bijection `H^{h,q}(stage n) → H^{h,q}(A)` for every `q`.

Injectivity: a class that dies in `A` dies in a later stage (`separated`), and the transition
maps from stage `n` on are injective on `H^{h,q}`. Surjectivity: a class of `A` comes from some
stage (`exhaustive`), its `(h, q)` component may be taken; from an earlier stage it is pushed
forward to stage `n`, from a later stage it is pulled back along the transition maps, which are
surjective on `H^{h,q}` from stage `n` on. -/
theorem incl_bijOn_Hdeg (hl : ∀ n : ℕ, (cone (F.next n)).CohHLE (-((n : ℤ) + 1)))
    {n : ℕ} {h : ℤ} (hn : 1 - h < (n : ℤ) + 1) (q : ℤ) :
    Set.BijOn (F.incl n).mapH ((F.stage n).Hdeg h q) (A.Hdeg h q) := by
  refine ⟨fun ξ hξ => (F.incl n).mapH_mem_Hdeg hξ, fun ξ hξ ξ' hξ' he => ?_,
    fun η hη => ?_⟩
  · refine sub_eq_zero.mp ?_
    have h0 : (F.incl n).mapH (ξ - ξ') = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨m, hm⟩ := F.separated n (ξ - ξ') h0
    exact F.eq_zero_of_trans_eq_zero hl hn m _ (sub_mem hξ hξ') hm
  · obtain ⟨n', η', rfl⟩ := F.exhaustive η
    have hη' : (F.incl n').mapH ((F.stage n').HProj (h, q) η') = (F.incl n').mapH η' := by
      rw [Hom.mapH_HProj, A.HProj_of_mem_Hdeg hη]
    have hmem := (F.stage n').HProj_mem (h, q) η'
    rw [← hη']
    rcases le_total n' n with hle | hle
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact ⟨_, F.trans_mem_Hdeg n' hmem m, F.incl_mapH_trans n' _ m⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨ξ, hξ, he⟩ := F.exists_incl_mapH_eq hl hn m _ hmem
      exact ⟨ξ, hξ, he⟩

/-- **The cohomology of `A` in bidegree `(h, q)` is that of a finite skeleton**
(F l.≈4066-4067): the linear isomorphism `H^{h,q}(stage n) ≃ H^{h,q}(A)` induced by `F.incl n`
of `incl_bijOn_Hdeg`, for `n + 1 > 1 - h`. -/
noncomputable def HdegEquiv (hl : ∀ n : ℕ, (cone (F.next n)).CohHLE (-((n : ℤ) + 1)))
    {n : ℕ} {h : ℤ} (hn : 1 - h < (n : ℤ) + 1) (q : ℤ) :
    (F.stage n).Hdeg h q ≃ₗ[k] A.Hdeg h q :=
  LinearEquiv.ofBijective
    ((F.incl n).mapH.restrict fun _ hξ => (F.incl n).mapH_mem_Hdeg hξ)
    (Set.BijOn.bijective (F.incl_bijOn_Hdeg hl hn q))

/-- `HdegEquiv` is the map induced by `F.incl n`. -/
theorem HdegEquiv_apply (hl : ∀ n : ℕ, (cone (F.next n)).CohHLE (-((n : ℤ) + 1)))
    {n : ℕ} {h : ℤ} (hn : 1 - h < (n : ℤ) + 1) (q : ℤ) (ξ : (F.stage n).Hdeg h q) :
    (F.HdegEquiv hl hn q ξ : A.H) = (F.incl n).mapH ξ :=
  rfl

end Filtration

end GComplex

end ExoticS4
