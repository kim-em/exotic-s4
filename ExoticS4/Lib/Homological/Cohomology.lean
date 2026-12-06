/-
Cohomology classes of bigraded complexes: induced maps, homogeneous projections on cohomology,
and transport of lower bounds along maps that are injective or surjective on cohomology.
-/
module

public import ExoticS4.Lib.Homological.GComplex

/-!
# Cohomology of bigraded complexes

General lemmas on `GComplex.H`, `GComplex.cls` and `GComplex.Hom.mapH`:

* `GComplex.exists_cls`: every class is the class of a cocycle;
* `GComplex.HProj`: the projection of `H` onto `H^{h,q}`, with `exists_sum_HProj`
  (`H = ⨁ H^{h,q}`, since the differential is homogeneous);
* `GComplex.CohGE.of_injective`, `GComplex.CohGE.of_surjective`,
  `GComplex.CohGE.of_jointlyQuasiIso`: transport of the bound `H_δ^{<n} = 0`.

These were first written in `ExoticS4.Lib.Homological.Survival`; they are here so that
`ExoticS4.Lib.Homological.RelativeBound` can use them.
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

/-! ### Coboundaries and homogeneous representatives -/

/-- A class vanishes exactly when its cocycle is a coboundary. -/
theorem cls_eq_zero_iff_exists (A : GComplex k) (x : A.V) (hx : A.d x = 0) :
    A.cls x hx = 0 ↔ ∃ y, A.d y = x := by
  change Submodule.Quotient.mk (p := A.coboundaries.comap A.cocycles.subtype)
    (⟨x, hx⟩ : A.cocycles) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  simp [coboundaries]

theorem cls_mem_Hdeg (A : GComplex k) {h q : ℤ} {x : A.V} (hx : A.d x = 0)
    (hdeg : x ∈ A.deg h q) : A.cls x hx ∈ A.Hdeg h q :=
  ⟨⟨x, hx⟩, hdeg, rfl⟩

/-- A class in `H^{h,q}` is the class of a homogeneous cocycle. -/
theorem exists_cls_of_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    ∃ (x : A.V) (hx : A.d x = 0), x ∈ A.deg h q ∧ A.cls x hx = ξ := by
  obtain ⟨⟨x, hx⟩, hdeg, rfl⟩ := hξ
  exact ⟨x, hx, hdeg, rfl⟩

theorem Hdeg_le_Hδ (A : GComplex k) {h q n : ℤ} (e : h + q = n) : A.Hdeg h q ≤ A.Hδ n := by
  obtain rfl : q = n - h := by omega
  exact le_iSup (fun h : ℤ => A.Hdeg h (n - h)) h

/-- A homogeneous coboundary has a homogeneous primitive. -/
theorem exists_primitive_of_mem_deg (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q)
    (y : A.V) (hy : A.d y = x) : ∃ y' ∈ A.deg (h - 1) q, A.d y' = x := by
  refine ⟨A.proj (h - 1, q) y, A.proj_mem (h - 1, q) y, ?_⟩
  rw [A.d_proj_shift]
  simp only [sub_add_cancel]
  rw [hy, A.proj_of_mem (h, q) hx]

/-- A class in `H_δ^n` vanishes as soon as its components in the bidegrees `(h, q)` with
`h + q = n` vanish. -/
theorem eq_zero_of_HProj_eq_zero (A : GComplex k) {n : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hδ n)
    (h0 : ∀ p : ℤ × ℤ, p.1 + p.2 = n → A.HProj p ξ = 0) : ξ = 0 := by
  obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
  rw [hs]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 + p.2 = n
  · exact h0 p hp
  · exact A.HProj_of_mem_Hδ hp hξ

/-- Cocycles that differ by a coboundary have the same class. -/
theorem cls_eq_of_sub_eq_d (A : GComplex k) {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0)
    (u : A.V) (hu : A.d u = x - y) : A.cls x hx = A.cls y hy := by
  change Submodule.Quotient.mk (p := A.coboundaries.comap A.cocycles.subtype)
    (⟨x, hx⟩ : A.cocycles) = Submodule.Quotient.mk (⟨y, hy⟩ : A.cocycles)
  rw [Submodule.Quotient.eq]
  exact ⟨u, hu⟩

theorem Hom.mapH_id (A : GComplex k) (ξ : A.H) : (Hom.id A).mapH ξ = ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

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

end ExoticS4
