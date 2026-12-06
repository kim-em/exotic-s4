/-
Exhaustive increasing filtrations of bigraded complexes, and natural quasi-isomorphisms of dg
functors.
-/
module

public import ExoticS4.Lib.Homological.DGCat.CofiberMap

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

The filtration results use exactness of cones. Strictness transport uses the
left and right cofiber comparisons from Jack McCarthy's proof in pull request 263.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- A lower bound can be weakened. -/
theorem CohGE.mono {n m : ℤ} (h : A.CohGE n) (hm : m ≤ n) : A.CohGE m :=
  fun j hj => h j (lt_of_lt_of_le hj hm)

/-- **Exactness of `H(A) → H(B) → H(cone φ)` at `H(B)`.** A class of `B` that dies in
`cone φ` comes from `A`: if `(0, b) = d(a', b') = (-d a', φ a' + d b')`, then `a'` is a cocycle
and `[b] = φ[a']`. -/
theorem exists_mapH_eq_of_coneIncl (φ : Hom A B) {η : B.H}
    (hη : (coneIncl φ).mapH η = 0) : ∃ ξ, φ.mapH ξ = η := by
  obtain ⟨b, hb, rfl⟩ := exists_cls η
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hη
  obtain ⟨⟨a', b'⟩, he⟩ := hη
  rw [cone_d_apply] at he
  have h1 : A.d a' = 0 := by
    have := congrArg Prod.fst he
    simpa [coneIncl] using this
  have h2 : φ.f a' + B.d b' = b := by
    have := congrArg Prod.snd he
    simpa [coneIncl] using this
  refine ⟨A.cls a' h1, ?_⟩
  rw [Hom.mapH_cls]
  unfold cls
  rw [Submodule.Quotient.eq]
  refine ⟨-b', ?_⟩
  simp only [map_neg, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
  rw [← h2]
  abel

/-- **Exactness of `H^{d-1}(cone φ) → H^d(A) → H^d(B)` at `H^{h,q}(A)`, `h + q = d`.** If
`a` is a cocycle of bidegree `(h, q)` with `φ a = d b`, then `b` may be replaced by its part
`b₀` of bidegree `(h - 1, q)`, and `(a, -b₀)` is a cocycle of `cone φ` of diagonal degree
`d - 1`; if that class vanishes, `(a, -b₀) = d(a'', b'')` and `a = d(-a'')`. -/
theorem eq_zero_of_mem_Hdeg_of_cone (φ : Hom A B) {d : ℤ} (hC : (cone φ).CohGE d) {h q : ℤ}
    (hd : h + q = d) {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) (h0 : φ.mapH ξ = 0) : ξ = 0 := by
  obtain ⟨⟨a, ha⟩, hdeg, rfl⟩ := hξ
  have ha' : A.d a = 0 := ha
  change A.cls a ha' = 0
  change φ.mapH (A.cls a ha') = 0 at h0
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
  obtain ⟨b, hb⟩ := h0
  have hb₀ : B.d (B.proj (h - 1, q) b) = φ.f a := by
    rw [B.d_proj_shift, hb]
    have e : (((h - 1, q) : ℤ × ℤ).1 + 1, ((h - 1, q) : ℤ × ℤ).2) = ((h, q) : ℤ × ℤ) := by
      ext <;> simp
    rw [e]
    exact B.proj_of_mem (h, q) (φ.deg_le h q hdeg)
  have hc : (cone φ).d ((a, -B.proj (h - 1, q) b) : A.V × B.V) = 0 := by
    rw [cone_d_apply, ha', map_neg, hb₀]
    simp
  have hmem : (cone φ).cls _ hc ∈ (cone φ).Hδ (d - 1) := by
    refine (le_iSup (fun h' : ℤ => (cone φ).Hdeg h' (d - 1 - h')) (h - 1)) ?_
    refine ⟨⟨_, hc⟩, ?_, rfl⟩
    rw [show d - 1 - (h - 1) = q by omega]
    refine (mem_cone_deg φ).mpr ⟨?_, neg_mem (B.proj_mem (h - 1, q) b)⟩
    rw [sub_add_cancel]
    exact hdeg
  rw [hC (d - 1) (by omega), Submodule.mem_bot, cls_eq_zero_iff_exists] at hmem
  obtain ⟨⟨a'', b''⟩, he⟩ := hmem
  rw [cone_d_apply] at he
  have e1 := congrArg Prod.fst he
  simp only at e1
  exact (cls_eq_zero_iff_exists A a ha').mpr ⟨-a'', by rw [map_neg, e1]⟩

/-- **Node H.15, exactness at `H(B)`.** For `φ : A → B`, the long exact sequence
`H^m(A) → H^m(B) → H^m(cone φ)` shows that a lower bound on `A` and on `cone φ` gives the same
bound on `B`.

Proof: let `b` be a cocycle of bidegree `(h, q)`, `h + q < n`. Then `(0, b)` is a cocycle of
`cone φ` of the same bidegree, so `(0, b) = d(a', b') = (-d a', φ a' + d b')`: `a'` is a
cocycle and `[b] = φ[a']`. By `Hom.exists_mem_Hδ_of_mapH_mem` the class `[a']` can be taken in
`H_δ^{h+q}(A) = 0`. -/
theorem cohGE_of_cone (φ : Hom A B) {n : ℤ} (hA : A.CohGE n) (hC : (cone φ).CohGE n) :
    B.CohGE n := by
  intro m hm
  rw [eq_bot_iff]
  intro η hη
  rw [Submodule.mem_bot]
  have hz : (coneIncl φ).mapH η = 0 := by
    have := (coneIncl φ).mapH_mem_Hδ hη
    rwa [hC m hm, Submodule.mem_bot] at this
  obtain ⟨ξ, rfl⟩ := exists_mapH_eq_of_coneIncl φ hz
  obtain ⟨ξ', hξ', h⟩ := φ.exists_mem_Hδ_of_mapH_mem hη
  rw [hA m hm, Submodule.mem_bot] at hξ'
  rw [← h, hξ', map_zero]

/-- **Node H.15, exactness at `H(A)`.** For `φ : A → B`, the long exact sequence
`H^{d-1}(cone φ) → H^d(A) → H^d(B)` shows that `φ` is injective on `H_δ^d(A)` when
`cone φ` is in `δ ≥ d`.

Proof: by the projections `HProj` it is enough to treat a cocycle `a` of bidegree `(h, q)`,
`h + q = d`, with `φ a = d b`; `b` may be taken of bidegree `(h - 1, q)`. Then `(a, -b)` is a
cocycle of `cone φ` of bidegree `(h - 1, q)`, hence a coboundary `d(a'', b'')`, and
`a = -d a''`. -/
theorem injective_of_cone_cohGE (φ : Hom A B) {d : ℤ} (hC : (cone φ).CohGE d)
    (ξ : A.H) (hξ : ξ ∈ A.Hδ d) (h0 : φ.mapH ξ = 0) : ξ = 0 := by
  obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
  rw [hs]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 + p.2 = d
  · exact eq_zero_of_mem_Hdeg_of_cone φ hC hp (A.HProj_mem p ξ)
      (by rw [φ.mapH_HProj, h0, map_zero])
  · exact A.HProj_of_mem_Hδ hp hξ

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

/-! ### Composition with a homotopy equivalence -/

section Comp

variable {k : Type} [CommRing k] (C : DGCat k)

/-- Post-composition `x ↦ u ∘ x` with a closed morphism `u : b → c` of bidegree `(0, 0)`. -/
def postComp {b c : C.Obj} (u : (C.Hom b c).V) (hu : (C.Hom b c).d u = 0)
    (hdeg : u ∈ (C.Hom b c).deg 0 0) (a : C.Obj) : GComplex.Hom (C.Hom a b) (C.Hom a c) where
  f := C.compL a b c u
  comm := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, C.d_compL, hu, map_zero, LinearMap.zero_apply,
      zero_add, (C.Hom b c).sgn_deg 0 0 u hdeg]
    simp
  deg_le h q _ hx := C.compL_mem a b c hdeg hx (zero_add h) (zero_add q)

/-- Pre-composition `y ↦ y ∘ u` with a closed morphism `u : a → b` of bidegree `(0, 0)`. -/
def preComp {a b : C.Obj} (u : (C.Hom a b).V) (hu : (C.Hom a b).d u = 0)
    (hdeg : u ∈ (C.Hom a b).deg 0 0) (c : C.Obj) : GComplex.Hom (C.Hom b c) (C.Hom a c) where
  f := (C.compL a b c).flip u
  comm := LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      C.d_compL, hu, map_zero, add_zero]
  deg_le h q _ hy := C.compL_mem a b c hy hdeg (add_zero h) (add_zero q)

/-- Post-composition with a homotopy equivalence is a quasi-isomorphism. -/
theorem postComp_quasiIso {b c : C.Obj} {u : (C.Hom b c).V} (hu : (C.Hom b c).d u = 0)
    (hdeg : u ∈ (C.Hom b c).deg 0 0) {v : (C.Hom c b).V} (hv : (C.Hom c b).d v = 0)
    (hvdeg : v ∈ (C.Hom c b).deg 0 0)
    (hvu : ∃ z, C.compL b c b v u = C.id b + (C.Hom b b).d z)
    (huv : ∃ z, C.compL c b c u v = C.id c + (C.Hom c c).d z) (a : C.Obj) :
    (C.postComp u hu hdeg a).QuasiIso := by
  obtain ⟨z, hz⟩ := hvu
  obtain ⟨z', hz'⟩ := huv
  refine GComplex.Hom.quasiIso_of_inverse _ (C.postComp v hv hvdeg a)
    (fun x hx => ⟨C.compL a b b z x, ?_⟩) (fun x hx => ⟨C.compL a c c z' x, ?_⟩)
  · change C.compL a c b v (C.compL a b c u x) = x + (C.Hom a b).d (C.compL a b b z x)
    rw [← C.compL_assoc, hz, map_add, LinearMap.add_apply, C.id_compL, C.d_compL, hx, map_zero,
      add_zero]
  · change C.compL a b c u (C.compL a c b v x) = x + (C.Hom a c).d (C.compL a c c z' x)
    rw [← C.compL_assoc, hz', map_add, LinearMap.add_apply, C.id_compL, C.d_compL, hx, map_zero,
      add_zero]

/-- Pre-composition with a homotopy equivalence is a quasi-isomorphism. -/
theorem preComp_quasiIso {a b : C.Obj} {u : (C.Hom a b).V} (hu : (C.Hom a b).d u = 0)
    (hdeg : u ∈ (C.Hom a b).deg 0 0) {v : (C.Hom b a).V} (hv : (C.Hom b a).d v = 0)
    (hvdeg : v ∈ (C.Hom b a).deg 0 0)
    (hvu : ∃ z, C.compL a b a v u = C.id a + (C.Hom a a).d z)
    (huv : ∃ z, C.compL b a b u v = C.id b + (C.Hom b b).d z) (c : C.Obj) :
    (C.preComp u hu hdeg c).QuasiIso := by
  obtain ⟨z, hz⟩ := hvu
  obtain ⟨z', hz'⟩ := huv
  refine GComplex.Hom.quasiIso_of_inverse _ (C.preComp v hv hvdeg c)
    (fun y hy => ⟨C.compL b b c ((C.Hom b c).sgn y) z', ?_⟩)
    (fun x hx => ⟨C.compL a a c ((C.Hom a c).sgn x) z, ?_⟩)
  · change C.compL b a c (C.compL a b c y u) v =
      y + (C.Hom b c).d (C.compL b b c ((C.Hom b c).sgn y) z')
    rw [C.compL_assoc, hz', map_add, C.compL_id, C.d_compL, GComplex.d_sgn, hy, map_zero, neg_zero,
      map_zero, LinearMap.zero_apply, zero_add, GComplex.sgn_sgn]
  · change C.compL a b c (C.compL b a c x v) u =
      x + (C.Hom a c).d (C.compL a a c ((C.Hom a c).sgn x) z)
    rw [C.compL_assoc, hz, map_add, C.compL_id, C.d_compL, GComplex.d_sgn, hx, map_zero, neg_zero,
      map_zero, LinearMap.zero_apply, zero_add, GComplex.sgn_sgn]

end Comp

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

namespace NatQuasiIso

variable {F G : DGFunctor C D} (η : NatQuasiIso F G) (a : C.Obj)

/-- Post-composition with `η`, `Hom_D(F a, F -) → Hom_D(F a, G -)`, where `C` acts on the target
through `G`. -/
def yonedaPost :
    (F.restrictLeft (D.yoneda (F.obj a))).Hom (G.restrictLeft (D.yoneda (F.obj a))) where
  app b := D.postComp (η.η b) (η.η_closed b) (η.η_deg b) (F.obj a)
  natural b c f x :=
    (D.compL_assoc (F.obj a) (F.obj b) (F.obj c) (G.obj c) x ((F.map b c).f f) (η.η c)).symm.trans
      ((congrArg (fun g => D.compL (F.obj a) (F.obj b) (G.obj c) g x) (η.natural b c f)).trans
        (D.compL_assoc (F.obj a) (F.obj b) (G.obj b) (G.obj c) x (η.η b) ((G.map b c).f f)))

/-- Pre-composition with `η a`, `Hom_D(G a, G -) → Hom_D(F a, G -)`. -/
def yonedaPre :
    (G.restrictLeft (D.yoneda (G.obj a))).Hom (G.restrictLeft (D.yoneda (F.obj a))) where
  app b := D.preComp (η.η a) (η.η_closed a) (η.η_deg a) (G.obj b)
  natural b c f y := D.compL_assoc (F.obj a) (G.obj a) (G.obj b) (G.obj c) (η.η a) y
    ((G.map b c).f f)

/-- The map `Hom_C(a, -) → Hom_D(F a, G -)`, `f ↦ G f ∘ η a = η ∘ F f`. -/
def yonedaMid : (C.yoneda a).Hom (G.restrictLeft (D.yoneda (F.obj a))) :=
  (G.restrictLeft (D.yoneda (F.obj a))).ofElement a (η.η a) (η.η_closed a) (η.η_deg a)

/-- Post-composition with `η a`, `Hom_D(F -, F a) → Hom_D(F -, G a)`. -/
def coyonedaPost :
    (F.restrictRight (D.coyoneda (F.obj a))).Hom (F.restrictRight (D.coyoneda (G.obj a))) where
  app b := D.postComp (η.η a) (η.η_closed a) (η.η_deg a) (F.obj b)
  natural c b f x := (D.compL_assoc (F.obj c) (F.obj b) (F.obj a) (G.obj a) ((F.map c b).f f) x
    (η.η a)).symm

/-- Pre-composition with `η`, `Hom_D(G -, G a) → Hom_D(F -, G a)`, where `C` acts on the target
through `F`. -/
def coyonedaPre :
    (G.restrictRight (D.coyoneda (G.obj a))).Hom (F.restrictRight (D.coyoneda (G.obj a))) where
  app b := D.preComp (η.η b) (η.η_closed b) (η.η_deg b) (G.obj a)
  natural c b f y :=
    (D.compL_assoc (F.obj c) (G.obj c) (G.obj b) (G.obj a) (η.η c) ((G.map c b).f f) y).trans
      ((congrArg (D.compL (F.obj c) (G.obj b) (G.obj a) y) (η.natural c b f).symm).trans
        (D.compL_assoc (F.obj c) (F.obj b) (G.obj b) (G.obj a) ((F.map c b).f f) (η.η b) y).symm)

/-- The map `Hom_C(-, a) → Hom_D(F -, G a)`, `f ↦ η a ∘ F f = G f ∘ η`. -/
def coyonedaMid : (C.coyoneda a).Hom (F.restrictRight (D.coyoneda (G.obj a))) where
  app b := (D.postComp (η.η a) (η.η_closed a) (η.η_deg a) (F.obj b)).comp (F.map b a)
  natural c b f x := by
    change D.compL (F.obj c) (F.obj a) (G.obj a) (η.η a)
        ((F.map c a).f ((C.comp c b a).f (x ⊗ₜ f))) =
      D.compL (F.obj c) (F.obj b) (G.obj a)
        (D.compL (F.obj b) (F.obj a) (G.obj a) (η.η a) ((F.map b a).f x)) ((F.map c b).f f)
    rw [F.map_comp]
    exact (D.compL_assoc (F.obj c) (F.obj b) (F.obj a) (G.obj a) ((F.map c b).f f)
      ((F.map b a).f x) (η.η a)).symm

theorem yonedaPost_yonedaMap (b : C.Obj) (f : (C.Hom a b).V) :
    ((η.yonedaPost a).app b).f (((F.yonedaMap a).app b).f f) = ((η.yonedaMid a).app b).f f :=
  η.natural a b f

theorem yonedaPre_yonedaMap (b : C.Obj) (f : (C.Hom a b).V) :
    ((η.yonedaPre a).app b).f (((G.yonedaMap a).app b).f f) = ((η.yonedaMid a).app b).f f :=
  rfl

theorem coyonedaPost_coyonedaMap (b : C.Obj) (f : (C.Hom b a).V) :
    ((η.coyonedaPost a).app b).f (((F.coyonedaMap a).app b).f f) =
      ((η.coyonedaMid a).app b).f f :=
  rfl

theorem coyonedaPre_coyonedaMap (b : C.Obj) (f : (C.Hom b a).V) :
    ((η.coyonedaPre a).app b).f (((G.coyonedaMap a).app b).f f) =
      ((η.coyonedaMid a).app b).f f :=
  (η.natural b a f).symm

end NatQuasiIso

/-- **Node H.14: strictness is invariant under natural quasi-isomorphism.**

Proof: for `a : C`, post-composition with `η` and pre-composition with `η a` are maps of left
`C`-modules `Hom_D(F a, F -) → Hom_D(F a, G -) ← Hom_D(G a, G -)`, where `C` acts on the middle
term through `G`; both are objectwise quasi-isomorphisms because `η` is invertible up to
homotopy, and by naturality they commute with the maps from `Hom_C(a, -)`. So the left cofibres
of `F` and `G` at `a` are joined by a zigzag of objectwise quasi-isomorphisms, and relative
bounds are invariant under these (`LeftModule.HasRelativeBound.of_quasiIso`). The right
cofibres are treated in the same way. -/
theorem IsStrict.of_natQuasiIso {F G : DGFunctor C D} (η : NatQuasiIso F G) (hF : F.IsStrict) :
    G.IsStrict := fun a => by
  refine ⟨?_, ?_⟩
  · have h₁ := LeftModule.HasRelativeBound.of_quasiIso
      (LeftModule.coneMap (F.yonedaMap a) (η.yonedaMid a) (η.yonedaPost a)
        (η.yonedaPost_yonedaMap a))
      (fun b => GComplex.coneMap_quasiIso _ _ _ (η.yonedaPost_yonedaMap a b)
        (D.postComp_quasiIso (η.η_closed b) (η.η_deg b) (η.θ_closed b) (η.θ_deg b) (η.θ_η b)
          (η.η_θ b) (F.obj a))) 1
    have h₂ := LeftModule.HasRelativeBound.of_quasiIso
      (LeftModule.coneMap (G.yonedaMap a) (η.yonedaMid a) (η.yonedaPre a)
        (η.yonedaPre_yonedaMap a))
      (fun b => GComplex.coneMap_quasiIso _ _ _ (η.yonedaPre_yonedaMap a b)
        (D.preComp_quasiIso (η.η_closed a) (η.η_deg a) (η.θ_closed a) (η.θ_deg a) (η.θ_η a)
          (η.η_θ a) (G.obj b))) 1
    exact h₂.mpr (h₁.mp (hF a).1)
  · have h₁ := RightModule.HasRelativeBound.of_quasiIso
      (RightModule.coneMap (F.coyonedaMap a) (η.coyonedaMid a) (η.coyonedaPost a)
        (η.coyonedaPost_coyonedaMap a))
      (fun b => GComplex.coneMap_quasiIso _ _ _ (η.coyonedaPost_coyonedaMap a b)
        (D.postComp_quasiIso (η.η_closed a) (η.η_deg a) (η.θ_closed a) (η.θ_deg a) (η.θ_η a)
          (η.η_θ a) (F.obj b))) 1
    have h₂ := RightModule.HasRelativeBound.of_quasiIso
      (RightModule.coneMap (G.coyonedaMap a) (η.coyonedaMid a) (η.coyonedaPre a)
        (η.coyonedaPre_coyonedaMap a))
      (fun b => GComplex.coneMap_quasiIso _ _ _ (η.coyonedaPre_coyonedaMap a b)
        (D.preComp_quasiIso (η.η_closed b) (η.η_deg b) (η.θ_closed b) (η.θ_deg b) (η.θ_η b)
          (η.η_θ b) (G.obj a))) 1
    exact h₂.mpr (h₁.mp (hF a).2)

end DGFunctor

end DGCat

end ExoticS4
