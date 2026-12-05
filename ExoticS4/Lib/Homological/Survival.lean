/-
The abstract survival lemma behind Theorem 13.1 of paper X (l.8132-8155): strict changes of
algebra, sign sectors, and injectivity of the length-zero pairing.
-/
module

public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Survival under a strict change of algebra, sector by sector

This file isolates the homological algebra of the proof of Theorem 13.1 of paper X
(X l.8137-8155) from the geometry.

* `DGCat.survival_of_strict` is the argument of the "upper path in sector `χ`"
  (X l.8145-8152): along a strict functor `F : C → D`, if a left `D`-module `L` and the cofibre
  of its unit have relative bound zero over `C`, then `L` has relative bound zero over `D` and
  pairing with the unit is injective on `H_δ^0` of every nonnegative right `D`-module.
* `DGCat.SectorSplitting` records a splitting of an algebra and of a pair of modules into two
  sign sectors (X l.8039-8094, "Splitting off the signs").
* `DGCat.sector_survival` is the whole proof of Theorem 13.1 after the lower path: strictness
  is required only sector by sector, the conclusion is nonnegativity of `M ⊗^L L` and
  injectivity of the pairing on the positive sector.

The review `blueprint/astra-skeleton-review.md` (items 2, 3) shows that the earlier form of the
interface was unsound: it allowed several objects without coverage, and it asked for strictness
of the unprojected map. Here every functor along which a bound is transported is surjective on
objects, and strictness is a hypothesis on the sector projections only.

## Status of the proofs

The three theorems named above are proved. They rest on the following statements about the
two-sided bar construction, which are `sorry` and are tracked as nodes `H.6`-`H.12` of
`PLAN.md`. Each is standard over a field; the docstrings give the argument.

* `barTensor_restrict_injective_of_strict` (H.6)
* `LeftModule.HasRelativeBound.restrict_of_strict`, `LeftModule.cone_ofElement_restrict_of_strict`
  (H.7)
* `DGFunctor.IsStrict.comp`, `DGFunctor.IsStrict.of_isQuasiFullyFaithful` (H.8)
* `SectorSplitting.barTensor_split` (H.9), `SectorSplitting.right_cohGE` (H.10),
  `SectorSplitting.restrict_hasRelativeBound`, `SectorSplitting.cone_ofElement_restrict` (H.11)
* `GComplex.CohGE.of_quasiIsomorphic` (H.12)

together with the earlier `LeftModule.hasRelativeBound_of_strict` (III.1) and
`LeftModule.pair_injective_of_cofiber_bound` (H.5).

All statements are over a field: over a general commutative ring the bar construction with
underived tensor products over `k` is not invariant under quasi-isomorphism (review item 12).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

namespace GComplex

variable {k : Type} [CommRing k] {A B C : GComplex k}

/-- A chain map sends cocycles to cocycles. -/
theorem Hom.map_closed (φ : Hom A B) {x : A.V} (hx : A.d x = 0) : B.d (φ.f x) = 0 := by
  have h := LinearMap.congr_fun φ.comm x
  simp only [LinearMap.comp_apply] at h
  rw [← h, hx, map_zero]

/-- A chain map preserves bidegrees. -/
theorem Hom.map_mem_deg (φ : Hom A B) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    φ.f x ∈ B.deg h q :=
  φ.deg_le h q hx

/-- The induced map on cohomology, on the class of a cocycle. -/
theorem Hom.mapH_cls (φ : Hom A B) (x : A.V) (hx : A.d x = 0) :
    φ.mapH (A.cls x hx) = B.cls (φ.f x) (φ.map_closed hx) :=
  rfl

/-- The class of a cocycle depends only on the cocycle. -/
theorem cls_congr (A : GComplex k) {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0) (h : x = y) :
    A.cls x hx = A.cls y hy := by
  subst h
  rfl

/-- Every cohomology class is the class of a cocycle. -/
theorem exists_cls (ξ : A.H) : ∃ (x : A.V) (hx : A.d x = 0), A.cls x hx = ξ := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact ⟨x, hx, rfl⟩

/-- The map on cohomology depends only on the underlying linear map. -/
theorem Hom.mapH_congr {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) (ξ : A.H) :
    φ.mapH ξ = ψ.mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, Hom.mapH_cls]
  congr 1
  exact h x

/-- Functoriality of the map on cohomology. -/
theorem Hom.mapH_comp (g : Hom B C) (f : Hom A B) (ξ : A.H) :
    (g.comp f).mapH ξ = g.mapH (f.mapH ξ) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

/-- The map on cohomology preserves the bidegree. -/
theorem Hom.mapH_mem_Hdeg (φ : Hom A B) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    φ.mapH ξ ∈ B.Hdeg h q := by
  obtain ⟨⟨x, hx⟩, hdeg, rfl⟩ := hξ
  exact ⟨⟨φ.f x, φ.map_closed hx⟩, φ.deg_le h q hdeg, rfl⟩

/-- The map on cohomology preserves the diagonal degree. -/
theorem Hom.mapH_mem_Hδ (φ : Hom A B) {n : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hδ n) :
    φ.mapH ξ ∈ B.Hδ n := by
  have h : A.Hδ n ≤ (B.Hδ n).comap φ.mapH := by
    refine iSup_le fun h ξ hξ => ?_
    exact (le_iSup (fun h : ℤ => B.Hdeg h (n - h)) h) (φ.mapH_mem_Hdeg hξ)
  exact h hξ

/-- A lower bound on cohomology passes back along a map that is injective on cohomology. -/
theorem CohGE.of_injective (φ : Hom A B) (hφ : Function.Injective φ.mapH) {n : ℤ}
    (hB : B.CohGE n) : A.CohGE n := by
  intro m hm
  rw [eq_bot_iff]
  intro ξ hξ
  have h := φ.mapH_mem_Hδ hξ
  rw [hB m hm] at h
  exact hφ (by simpa using h)

/-- Two chain maps out of `A` that together identify `H A` with `H B × H C`: the
cohomological form of `A ≃ B ⊕ C`. -/
def JointlyQuasiIso (f : Hom A B) (g : Hom A C) : Prop :=
  Function.Bijective (fun ξ : A.H => (f.mapH ξ, g.mapH ξ))

/-- A lower bound on both summands gives a lower bound on the total complex. -/
theorem CohGE.of_jointlyQuasiIso {f : Hom A B} {g : Hom A C} (h : JointlyQuasiIso f g) {n : ℤ}
    (hB : B.CohGE n) (hC : C.CohGE n) : A.CohGE n := by
  intro m hm
  rw [eq_bot_iff]
  intro ξ hξ
  have h1 := f.mapH_mem_Hδ hξ
  have h2 := g.mapH_mem_Hδ hξ
  rw [hB m hm] at h1
  rw [hC m hm] at h2
  refine h.1 ?_
  simp only [map_zero]
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-! ### Homogeneous projections on cohomology -/

/-- The differential intertwines the homogeneous projections. -/
theorem d_proj_shift (A : GComplex k) (p : ℤ × ℤ) (x : A.V) :
    A.d (A.proj p x) = A.proj (p.1 + 1, p.2) (A.d x) := by
  suffices h : A.d ∘ₗ A.proj p = A.proj (p.1 + 1, p.2) ∘ₗ A.d from LinearMap.congr_fun h x
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply]
  by_cases hp : (h, q) = p
  · subst hp
    rw [A.proj_of_mem (h, q) hx, A.proj_of_mem (h + 1, q) (A.d_deg h q x hx)]
  · rw [A.proj_of_mem_ne (r := (h, q)) hp hx, map_zero,
      A.proj_of_mem_ne (r := (h + 1, q)) (fun e => hp (by
        have h1 := congrArg Prod.fst e
        have h2 := congrArg Prod.snd e
        exact Prod.ext (by simpa using h1) (by simpa using h2))) (A.d_deg h q x hx)]

/-- A chain map commutes with the homogeneous projections. -/
theorem Hom.proj_apply (φ : Hom A B) (p : ℤ × ℤ) (x : A.V) :
    φ.f (A.proj p x) = B.proj p (φ.f x) := by
  suffices h : φ.f ∘ₗ A.proj p = B.proj p ∘ₗ φ.f from LinearMap.congr_fun h x
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply]
  by_cases hp : (h, q) = p
  · subst hp
    rw [A.proj_of_mem (h, q) hx, B.proj_of_mem (h, q) (φ.deg_le h q hx)]
  · rw [A.proj_of_mem_ne (r := (h, q)) hp hx, map_zero,
      B.proj_of_mem_ne (r := (h, q)) hp (φ.deg_le h q hx)]

/-- Every element is the sum of finitely many of its homogeneous projections. -/
theorem exists_sum_proj (A : GComplex k) (x : A.V) :
    ∃ s : Finset (ℤ × ℤ), x = ∑ p ∈ s, A.proj p x := by
  classical
  refine ⟨(A.decomp.symm x).support, ?_⟩
  have h : A.decomp (A.decomp.symm x) = x := A.decomp.apply_symm_apply x
  conv_lhs => rw [← h]
  change DirectSum.coeLinearMap _ (A.decomp.symm x) = _
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum]
  rfl

/-- The projection of cohomology to bidegree `p`. -/
noncomputable def HProj (A : GComplex k) (p : ℤ × ℤ) : A.H →ₗ[k] A.H :=
  Submodule.mapQ _ _
    ((A.proj p).restrict (p := A.cocycles) (q := A.cocycles) (fun x hx => by
      simp only [cocycles, LinearMap.mem_ker] at hx ⊢
      rw [A.d_proj_shift, hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨A.proj (p.1 - 1, p.2) y, ?_⟩
      simp only [Submodule.coe_subtype] at hy
      simp [A.d_proj_shift, hy])

theorem HProj_cls (A : GComplex k) (p : ℤ × ℤ) (x : A.V) (hx : A.d x = 0) :
    A.HProj p (A.cls x hx) = A.cls (A.proj p x) (by rw [A.d_proj_shift, hx, map_zero]) :=
  rfl

theorem HProj_mem (A : GComplex k) (p : ℤ × ℤ) (ξ : A.H) : A.HProj p ξ ∈ A.Hdeg p.1 p.2 := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact ⟨⟨A.proj p x, by simp [cocycles, A.d_proj_shift, hx]⟩, A.proj_mem p x, rfl⟩

theorem HProj_of_mem_ne (A : GComplex k) {p r : ℤ × ℤ} (hne : r ≠ p) {ξ : A.H}
    (hξ : ξ ∈ A.Hdeg r.1 r.2) : A.HProj p ξ = 0 := by
  obtain ⟨⟨x, hx⟩, hdeg, rfl⟩ := hξ
  have hx' : A.d x = 0 := hx
  change A.HProj p (A.cls x hx') = 0
  rw [HProj_cls]
  exact (A.cls_congr _ (by simp) (A.proj_of_mem_ne hne hdeg)).trans
    (map_zero (Submodule.mkQ _))

/-- A projection of the wrong diagonal degree kills `H_δ^m`. -/
theorem HProj_of_mem_Hδ (A : GComplex k) {p : ℤ × ℤ} {m : ℤ} (hp : p.1 + p.2 ≠ m) {ξ : A.H}
    (hξ : ξ ∈ A.Hδ m) : A.HProj p ξ = 0 := by
  have h : A.Hδ m ≤ LinearMap.ker (A.HProj p) := by
    refine iSup_le fun h ξ hξ => ?_
    exact A.HProj_of_mem_ne (r := (h, m - h)) (fun e => hp (by rw [← e]; simp)) hξ
  exact h hξ

theorem Hom.mapH_HProj (φ : Hom A B) (p : ℤ × ℤ) (ξ : A.H) :
    φ.mapH (A.HProj p ξ) = B.HProj p (φ.mapH ξ) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rw [HProj_cls, Hom.mapH_cls, Hom.mapH_cls, HProj_cls]
  exact B.cls_congr _ _ (φ.proj_apply p x)

/-- Every class is the sum of finitely many of its homogeneous projections. -/
theorem exists_sum_HProj (A : GComplex k) (ξ : A.H) :
    ∃ s : Finset (ℤ × ℤ), ξ = ∑ p ∈ s, A.HProj p ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  obtain ⟨s, hs⟩ := A.exists_sum_proj x
  refine ⟨s, ?_⟩
  have h : (⟨x, hx⟩ : A.cocycles) =
      ∑ p ∈ s, ⟨A.proj p x, by simp [cocycles, A.d_proj_shift, hx]⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs
  change Submodule.mkQ _ (⟨x, hx⟩ : A.cocycles) = _
  rw [h, map_sum]
  rfl

/-- **Diagonal lifting.** A class whose image has diagonal degree `m` has the same image as a
class of diagonal degree `m`: cohomology is the direct sum of the `H_δ^m`, because the
differential is homogeneous. -/
theorem Hom.exists_mem_Hδ_of_mapH_mem (φ : Hom A B) {m : ℤ} {ξ : A.H}
    (hξ : φ.mapH ξ ∈ B.Hδ m) : ∃ ξ' ∈ A.Hδ m, φ.mapH ξ' = φ.mapH ξ := by
  classical
  obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
  refine ⟨∑ p ∈ s with p.1 + p.2 = m, A.HProj p ξ, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun p hp => ?_
    have hm : p.2 = m - p.1 := by have := (Finset.mem_filter.mp hp).2; omega
    have := A.HProj_mem p ξ
    rw [hm] at this
    exact (le_iSup (fun h : ℤ => A.Hdeg h (m - h)) p.1) this
  · conv_rhs => rw [hs]
    rw [map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rfl
    · rw [φ.mapH_HProj, B.HProj_of_mem_Hδ hp hξ]

/-- A lower bound on cohomology passes forward along a map that is surjective on
cohomology. -/
theorem CohGE.of_surjective (φ : Hom A B) (hφ : Function.Surjective φ.mapH) {n : ℤ}
    (hA : A.CohGE n) : B.CohGE n := by
  intro m hm
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, rfl⟩ := hφ η
  obtain ⟨ξ', hξ', h⟩ := φ.exists_mem_Hδ_of_mapH_mem hη
  rw [hA m hm] at hξ'
  rw [Submodule.mem_bot] at hξ' ⊢
  rw [← h, hξ', map_zero]

end GComplex

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- **Node H.12.** A lower bound on cohomology is invariant under a zigzag of
quasi-isomorphisms.

Proof: a quasi-isomorphism is a bijection on `H` that preserves `H_δ^m` for every `m`
(`Hom.mapH_mem_Hδ`); since `H` is the direct sum of the `H_δ^m` (the differential is
homogeneous), it is a bijection on each `H_δ^m`. -/
theorem CohGE.of_quasiIsomorphic (h : QuasiIsomorphic A B) {n : ℤ} (hA : A.CohGE n) :
    B.CohGE n := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact CohGE.of_surjective g hg.2 (CohGE.of_injective f hf.1 hA)

end GComplex

namespace DGCat

variable {k : Type} [Field k] {C D E : DGCat k}

/-- Transport of an element of a left module along an equality of objects. -/
def LeftModule.elemAt (L : C.LeftModule) {c c' : C.Obj} (h : c' = c) (x : (L.obj c).V) :
    (L.obj c').V :=
  h ▸ x

theorem LeftModule.elemAt_closed (L : C.LeftModule) {c c' : C.Obj} (h : c' = c)
    {x : (L.obj c).V} (hx : (L.obj c).d x = 0) : (L.obj c').d (L.elemAt h x) = 0 := by
  subst h
  exact hx

theorem LeftModule.elemAt_deg (L : C.LeftModule) {c c' : C.Obj} (h : c' = c)
    {x : (L.obj c).V} {p q : ℤ} (hx : x ∈ (L.obj c).deg p q) :
    L.elemAt h x ∈ (L.obj c').deg p q := by
  subst h
  exact hx

namespace DGFunctor

/-- Composition of dg functors, in diagrammatic order: `F.comp G` is `F` followed by `G`. -/
def comp (F : DGFunctor C D) (G : DGFunctor D E) : DGFunctor C E where
  obj a := G.obj (F.obj a)
  map a b := (G.map (F.obj a) (F.obj b)).comp (F.map a b)
  map_id a := by
    simp only [GComplex.Hom.comp, LinearMap.comp_apply, F.map_id, G.map_id]
  map_comp a b c f g := by
    simp only [GComplex.Hom.comp, LinearMap.comp_apply, F.map_comp, G.map_comp]

end DGFunctor

/-! ### Statements about the bar construction (scaffolding, nodes H.6-H.8) -/

/-- **Node H.6: the length-zero term of the relative bar injects** (X l.8147-8151). Let
`F : C → D` be strict and surjective on objects, `M` a right `D`-module in `δ ≥ 0` and `L` a
left `D`-module whose restriction has relative bound zero over `C`. Then the comparison
`M ⊗^L_C L → M ⊗^L_D L` is injective on `H_δ^0`.

"Compute `M ⊗_{R^χ} K^χ` by the bar relative to `F'`. With `D` the cofiber of `F' → R^χ`, each
normalized layer `(M ⊗_{F'} D^{⊗ n} ⊗_{F'} K^χ)[n]` is nonnegative. Indeed the `n` copies of `D`
raise the bound by `n`, tensoring with `K^χ` preserves it, and `[n]` lowers it by `n`. It
follows that length zero injects on `H_δ^0` into the realization."

Proof: after replacing `D` by the equivalent category with the objects of `C`, the complex
`M ⊗^L_D L` is filtered by the relative bar length, with layers as displayed. The quotient by
the length-zero term is filtered by complexes in `δ ≥ 0`, so its `H_δ^{-1}` vanishes. -/
theorem barTensor_restrict_injective_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) (hM : M.CohGE 0) (L : D.LeftModule)
    (hL : (F.restrictLeft L).HasRelativeBound 0) :
    ∃ Φ : GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft L)) (barTensor M L),
      (∀ (c : C.Obj) (m : (M.obj (F.obj c)).V) (x : (L.obj (F.obj c)).V),
        Φ.f ((barPair (F.restrictRight M) (F.restrictLeft L) c).f (m ⊗ₜ x)) =
          (barPair M L (F.obj c)).f (m ⊗ₜ x)) ∧
      ∀ η ∈ (barTensor (F.restrictRight M) (F.restrictLeft L)).Hδ 0, Φ.mapH η = 0 → η = 0 := by
  sorry

/-- **Node H.7: restriction along a strict functor preserves relative bounds** (X l.8138-8139:
"Induction along the strict map to `R̂₃` preserves the bound"). Stated for a module that is
itself restricted along a second functor `G`, so that no equation between restrictions is
needed; `G` is arbitrary.

Proof: for a right `C`-module `T` in `δ ≥ 0`, `T ⊗^L_C F^*L' ≃ (T ⊗^L_C D) ⊗^L_D L'`. The
induced module `T ⊗^L_C D` at `F a` is an extension of `T ⊗^L_C leftCofiber F a`, in `δ ≥ 1`,
by `T a`; so it is in `δ ≥ 0` at every object, since `F` is surjective on objects. -/
theorem LeftModule.HasRelativeBound.restrict_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (G : DGFunctor D E)
    {L : E.LeftModule} {d : ℤ} (hL : (G.restrictLeft L).HasRelativeBound d) :
    ((F.comp G).restrictLeft L).HasRelativeBound d := by
  sorry

/-- **Node H.7, cofibre of the unit** (X l.8138-8141: induction "is an isomorphism on `H_δ^0`
(both `H_δ^{-1}`, `H_δ^0` vanish on the tested cofiber)").

Proof: `Hom_C(a, -) → F^* Hom_D(F a, -) → F^* L'` gives a triangle
`leftCofiber F a → cone_C → F^* cone_D`; the first has relative bound one and the last has
relative bound zero by `HasRelativeBound.restrict_of_strict`. -/
theorem LeftModule.cone_ofElement_restrict_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (G : DGFunctor D E)
    (L : E.LeftModule) (a : C.Obj)
    (x : ((G.restrictLeft L).obj (F.obj a)).V) (hx : ((G.restrictLeft L).obj (F.obj a)).d x = 0)
    (hdeg : x ∈ ((G.restrictLeft L).obj (F.obj a)).deg 0 0)
    (h : (LeftModule.cone
      ((G.restrictLeft L).ofElement (F.obj a) x hx hdeg)).HasRelativeBound 0) :
    (LeftModule.cone
      (((F.comp G).restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0 := by
  sorry

/-- **Node H.8: strict functors compose** (X l.8017-8018: "The arrows `F₁ → F₂ → R` are
composites of the following strict changes").

Proof: `cofib(C → E)` is an extension of `cofib(D → E)` restricted to `C` by `cofib(C → D)`,
and restriction along the strict `F` preserves the bound one (as in `restrict_of_strict`). -/
theorem DGFunctor.IsStrict.comp {F : DGFunctor C D} {G : DGFunctor D E} (hF : F.IsStrict)
    (hsurj : Function.Surjective F.obj) (hG : G.IsStrict) : (F.comp G).IsStrict := by
  sorry

/-- **Node H.8: a quasi-equivalence is strict.** Its cofibres are objectwise acyclic, and over
a field the bar construction of an acyclic module is acyclic. -/
theorem DGFunctor.IsStrict.of_isQuasiFullyFaithful {F : DGFunctor C D}
    (hF : F.IsQuasiFullyFaithful) : F.IsStrict := by
  sorry

/-! ### The survival lemma in one sector -/

/-- The pairing with a fixed element is the length-zero pairing. -/
theorem barPairWith_f (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) (m : (M.obj c).V) :
    (barPairWith M L c x hx hdeg).f m = (barPair M L c).f (m ⊗ₜ x) :=
  rfl

/-- **The survival lemma** (X l.8145-8152, the upper path in one sector). Let `F : C → D` be
strict and surjective on objects. Let `L` be a left `D`-module with a closed element `x` of
bidegree `(0, 0)` at `F a`, such that over `C` both `L` and the cofibre of
`Hom_C(a, -) → L`, `f ↦ f • x`, have relative bound zero. Then `L` has relative bound zero over
`D`, and for every right `D`-module `M` in `δ ≥ 0` the pairing `ξ ↦ ξ ⊗ x` is injective on
`H_δ^0 M(F a)`. -/
theorem survival_of_strict (F : DGFunctor C D) (hsurj : Function.Surjective F.obj)
    (hF : F.IsStrict) (L : D.LeftModule) (a : C.Obj) (x : (L.obj (F.obj a)).V)
    (hx : (L.obj (F.obj a)).d x = 0) (hdeg : x ∈ (L.obj (F.obj a)).deg 0 0)
    (hL : (F.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((F.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0) :
    L.HasRelativeBound 0 ∧
      ∀ M : D.RightModule, M.CohGE 0 → ∀ ξ ∈ (M.obj (F.obj a)).Hδ 0,
        (barPairWith M L (F.obj a) x hx hdeg).mapH ξ = 0 → ξ = 0 := by
  refine ⟨LeftModule.hasRelativeBound_of_strict F hsurj hF L 0 hL, fun M hM ξ hξ h0 => ?_⟩
  obtain ⟨Φ, hΦ, hinj⟩ := barTensor_restrict_injective_of_strict F hsurj hF M hM L hL
  have hres : (F.restrictRight M).CohGE 0 := fun c => hM (F.obj c)
  have key : ∀ ξ : (M.obj (F.obj a)).H,
      Φ.mapH ((barPairWith (F.restrictRight M) (F.restrictLeft L) a x hx hdeg).mapH ξ) =
      (barPairWith M L (F.obj a) x hx hdeg).mapH ξ := by
    intro ξ
    obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls ξ
    exact GComplex.cls_congr _ _ _ (hΦ a m x)
  have h1 : (barPairWith (F.restrictRight M) (F.restrictLeft L) a x hx hdeg).mapH ξ = 0 :=
    hinj _ (GComplex.Hom.mapH_mem_Hδ _ hξ) ((key ξ).trans h0)
  exact LeftModule.pair_injective_of_cofiber_bound (F.restrictLeft L) a x hx hdeg hcone
    (F.restrictRight M) hres ξ hξ h1

/-! ### Sign sectors -/

/-- **A splitting into two sign sectors** (X l.8039-8094). The sectors are indexed by `Bool`,
with `true` the positive sector.

"Splitting the regular module by the `p_χ` splits its endomorphism algebra. Indeed the
cohomology of every off-diagonal Hom is zero by centrality. Consequently each algebra from `F₁`
through `F₂` to `R` splits into these factors ... The projection to the `χ` factor agrees with
localization at `p_χ`" (X l.8068-8073).

* `alg χ`, `proj χ`: the factor `R^χ` and the projection `R → R^χ`.
* `alg_split`: `R → R^+ × R^-` is a quasi-isomorphism on morphism complexes.
* `right χ`, `left χ`: the summands `N^χ`, `K^χ` as modules over `R^χ`.
* `toRight χ`, `toLeft χ`: the projections of the modules, maps of `R`-modules.
* `right_split`, `left_split`: `N ≃ N^+ ⊕ N^-` and `K ≃ K^+ ⊕ K^-` objectwise. -/
structure SectorSplitting (R : DGCat k) (M : R.RightModule) (L : R.LeftModule) where
  /-- The factor `R^χ`. -/
  alg : Bool → DGCat k
  /-- The projection `R → R^χ`. -/
  proj : ∀ χ, DGFunctor R (alg χ)
  proj_surj : ∀ χ, Function.Surjective (proj χ).obj
  alg_split : ∀ a b, GComplex.JointlyQuasiIso ((proj true).map a b) ((proj false).map a b)
  /-- The summand `N^χ`. -/
  right : ∀ χ, (alg χ).RightModule
  /-- The summand `K^χ`. -/
  left : ∀ χ, (alg χ).LeftModule
  /-- The projection `N → N^χ`. -/
  toRight : ∀ χ, M.Hom ((proj χ).restrictRight (right χ))
  /-- The projection `K → K^χ`. -/
  toLeft : ∀ χ, L.Hom ((proj χ).restrictLeft (left χ))
  right_split : ∀ c, GComplex.JointlyQuasiIso ((toRight true).app c) ((toRight false).app c)
  left_split : ∀ c, GComplex.JointlyQuasiIso ((toLeft true).app c) ((toLeft false).app c)

namespace SectorSplitting

variable {R : DGCat k} {M : R.RightModule} {L : R.LeftModule} (S : SectorSplitting R M L)

/-- **Node H.9: the sewing splits into sectors** (X l.8153: "Summing over the sectors").
`M ⊗^L_R L ≃ (M^+ ⊗^L_{R^+} L^+) ⊕ (M^- ⊗^L_{R^-} L^-)`, compatibly with the length-zero
pairings.

Proof: `R` is quasi-isomorphic to the full subcategory of `R^+ × R^-` on the objects
`(proj a, proj a)`, which generates the product under sums and retracts because the
projections are surjective on objects; the bar construction is invariant under
quasi-equivalence and Morita equivalence, and over a product it is the sum of the bar
constructions of the factors. -/
theorem barTensor_split :
    ∃ Φ : ∀ χ, GComplex.Hom (barTensor M L) (barTensor (S.right χ) (S.left χ)),
      (∀ χ (c : R.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        (Φ χ).f ((barPair M L c).f (m ⊗ₜ x)) =
          (barPair (S.right χ) (S.left χ) ((S.proj χ).obj c)).f
            (((S.toRight χ).app c).f m ⊗ₜ ((S.toLeft χ).app c).f x)) ∧
      GComplex.JointlyQuasiIso (Φ true) (Φ false) := by
  sorry

/-- **Node H.10.** A lower bound on `M` gives the same bound on each sector
("Take `M = N_f^χ`, nonnegative by Theorem 10.6", X l.8145).

Proof: `H M(c) → H M^χ(proj c)` is surjective and preserves each `H_δ^m`, cohomology is the
direct sum of the `H_δ^m`, and `proj χ` is surjective on objects. -/
theorem right_cohGE {n : ℤ} (hM : M.CohGE n) (χ : Bool) : (S.right χ).CohGE n := by
  intro c
  obtain ⟨c, rfl⟩ := S.proj_surj χ c
  have hsurj : ∀ χ, Function.Surjective ((S.toRight χ).app c).mapH := by
    intro χ η
    cases χ
    · obtain ⟨ξ, hξ⟩ := (S.right_split c).2 (0, η)
      exact ⟨ξ, congrArg Prod.snd hξ⟩
    · obtain ⟨ξ, hξ⟩ := (S.right_split c).2 (η, 0)
      exact ⟨ξ, congrArg Prod.fst hξ⟩
  exact GComplex.CohGE.of_surjective _ (hsurj χ) (hM c)

/-- **Node H.11.** A relative bound on `L` over a third category `C` gives the same bound on
each sector ("each summand `K^χ` has relative bound zero over `F'`", X l.8141-8142).

Proof: `G^* L ≃ G^* L^+ ⊕ G^* L^-` objectwise as left `C`-modules, the bar construction is
additive and invariant under objectwise quasi-isomorphism over a field. -/
theorem restrict_hasRelativeBound (G : DGFunctor C R) {d : ℤ}
    (h : (G.restrictLeft L).HasRelativeBound d) (χ : Bool) :
    ((G.comp (S.proj χ)).restrictLeft (S.left χ)).HasRelativeBound d := by
  sorry

/-- **Node H.11, cofibre of the unit** ("the injection lands already in
`H_δ^0(T ⊗_{F'} K^+)`. Indeed the `F'`-linear map from the regular module given by the unit
factors there (before testing) since `k_O` belongs to `K^+`", X l.8142-8144).

If the class of `x` vanishes in the other sector, the cofibre of the unit of the sector `χ` is a
summand of the cofibre of the unit of `L`.

Proof: the component `Hom(a, -) → G^* L^{¬χ}` is `f ↦ f • x'` with `x' = d y` for some `y` of
bidegree `(-1, 0)`, so it is null-homotopic by `f ↦ ± f • y`; hence
`cone(Hom(a, -) → G^* L) ≃ cone(Hom(a, -) → G^* L^χ) ⊕ G^* L^{¬χ}`. -/
theorem cone_ofElement_restrict (G : DGFunctor C R) (a : C.Obj)
    (x : (L.obj (G.obj a)).V) (hx : (L.obj (G.obj a)).d x = 0)
    (hdeg : x ∈ (L.obj (G.obj a)).deg 0 0) (χ : Bool)
    (hx0 : ((S.toLeft (!χ)).app (G.obj a)).mapH ((L.obj (G.obj a)).cls x hx) = 0)
    (h : (LeftModule.cone ((G.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0) :
    (LeftModule.cone (((G.comp (S.proj χ)).restrictLeft (S.left χ)).ofElement a
      (((S.toLeft χ).app (G.obj a)).f x) (((S.toLeft χ).app (G.obj a)).map_closed hx)
      (((S.toLeft χ).app (G.obj a)).map_mem_deg hdeg))).HasRelativeBound 0 := by
  sorry

end SectorSplitting

/-- `sector_survival` at the object `G a` itself. -/
theorem sector_survival_aux {F' R : DGCat k} (G : DGFunctor F' R) (M : R.RightModule)
    (L : R.LeftModule) (S : SectorSplitting R M L) (a : F'.Obj)
    (x : (L.obj (G.obj a)).V) (hx : (L.obj (G.obj a)).d x = 0)
    (hdeg : x ∈ (L.obj (G.obj a)).deg 0 0)
    (hstrict : ∀ χ, (G.comp (S.proj χ)).IsStrict)
    (hsurj : ∀ χ, Function.Surjective (G.comp (S.proj χ)).obj)
    (hL : (G.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((G.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0)
    (hplus : ((S.toLeft false).app (G.obj a)).mapH ((L.obj (G.obj a)).cls x hx) = 0)
    (hM : M.CohGE 0) :
    (barTensor M L).CohGE 0 ∧
      ∀ ξ ∈ (M.obj (G.obj a)).Hδ 0, ((S.toRight false).app (G.obj a)).mapH ξ = 0 →
        (barPairWith M L (G.obj a) x hx hdeg).mapH ξ = 0 → ξ = 0 := by
  obtain ⟨Φ, hΦ, hsplit⟩ := S.barTensor_split
  have hbound : ∀ χ, (S.left χ).HasRelativeBound 0 := fun χ =>
    LeftModule.hasRelativeBound_of_strict (G.comp (S.proj χ)) (hsurj χ) (hstrict χ) (S.left χ) 0
      (S.restrict_hasRelativeBound G hL χ)
  refine ⟨GComplex.CohGE.of_jointlyQuasiIso hsplit
    (hbound true (S.right true) (S.right_cohGE hM true))
    (hbound false (S.right false) (S.right_cohGE hM false)), fun ξ hξ hneg h0 => ?_⟩
  have hsurv := (survival_of_strict (G.comp (S.proj true)) (hsurj true) (hstrict true)
    (S.left true) a (((S.toLeft true).app (G.obj a)).f x)
    (((S.toLeft true).app (G.obj a)).map_closed hx)
    (((S.toLeft true).app (G.obj a)).map_mem_deg hdeg)
    (S.restrict_hasRelativeBound G hL true)
    (S.cone_ofElement_restrict G a x hx hdeg true hplus hcone)).2
    (S.right true) (S.right_cohGE hM true)
  have key : ∀ ξ : (M.obj (G.obj a)).H,
      (Φ true).mapH ((barPairWith M L (G.obj a) x hx hdeg).mapH ξ) =
      (barPairWith (S.right true) (S.left true) ((S.proj true).obj (G.obj a))
        (((S.toLeft true).app (G.obj a)).f x) (((S.toLeft true).app (G.obj a)).map_closed hx)
        (((S.toLeft true).app (G.obj a)).map_mem_deg hdeg)).mapH
          (((S.toRight true).app (G.obj a)).mapH ξ) := by
    intro ξ
    obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls ξ
    exact GComplex.cls_congr _ _ _ (hΦ true (G.obj a) m x)
  have hpos : ((S.toRight true).app (G.obj a)).mapH ξ = 0 :=
    hsurv _ (GComplex.Hom.mapH_mem_Hδ _ hξ) ((key ξ).symm.trans (by rw [h0, map_zero]))
  refine (S.right_split (G.obj a)).1 ?_
  simp only [map_zero]
  exact Prod.ext hpos hneg

/-- **Survival under sewing, sector by sector** (the proof of Theorem 13.1, X l.8137-8155,
after the lower path).

Let `G : F' → R` be a dg functor, `M`, `L` a right and a left `R`-module split into sign
sectors, and `x` a closed element of `L` of bidegree `(0, 0)` at an object `c = G a` whose
class lies in the positive sector. Suppose

* each sector projection `F' → R → R^χ` is strict and surjective on objects;
* over `F'`, the module `L` and the cofibre of its unit `x` have relative bound zero;
* `M` is in `δ ≥ 0`.

Then `M ⊗^L_R L` is in `δ ≥ 0`, and the pairing with `x` is injective on the classes of
`H_δ^0 M(c)` in the positive sector. -/
theorem sector_survival {F' R : DGCat k} (G : DGFunctor F' R) (M : R.RightModule)
    (L : R.LeftModule) (S : SectorSplitting R M L) (a : F'.Obj) (c : R.Obj) (hc : G.obj a = c)
    (x : (L.obj c).V) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (hstrict : ∀ χ, (G.comp (S.proj χ)).IsStrict)
    (hsurj : ∀ χ, Function.Surjective (G.comp (S.proj χ)).obj)
    (hL : (G.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((G.restrictLeft L).ofElement a (L.elemAt hc x)
      (L.elemAt_closed hc hx) (L.elemAt_deg hc hdeg))).HasRelativeBound 0)
    (hplus : ((S.toLeft false).app c).mapH ((L.obj c).cls x hx) = 0)
    (hM : M.CohGE 0) :
    (barTensor M L).CohGE 0 ∧
      ∀ ξ ∈ (M.obj c).Hδ 0, ((S.toRight false).app c).mapH ξ = 0 →
        (barPairWith M L c x hx hdeg).mapH ξ = 0 → ξ = 0 := by
  subst hc
  exact sector_survival_aux G M L S a x hx hdeg hstrict hsurj hL hcone hplus hM

end DGCat

end ExoticS4
