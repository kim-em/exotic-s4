/-
Generator reduction on cohomology (node K.3m.coh of `PLAN.md`, towards node K.3m of
`blueprint/blueprint-F.md`; paper F, l.1328-1330).
-/
module

public import ExoticS4.Lib.Strict.GeneratorsMorita
public import ExoticS4.Lib.Strict.TowerCohomology
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Restriction to split generators on tower cohomology

`Lib/Strict/GeneratorsMorita.lean` shows that restriction to a full subcategory of split
generators is injective and surjective on cohomology of the totalized Hochschild tower, phrased
with cocycles. This file packages the statement on `Tower.Cohomology` and makes it stable under
the operations needed to compare different generating subcategories:

* `Tower.Map.cohomology`: a map of towers induces a linear map on `Tower.Cohomology n`,
  functorially (`Tower.Map.cohomology_id`, `Tower.Map.cohomology_comp`).
* `Coeff.restrictCohomologyEquiv`: restriction to split generators is a linear equivalence
  `M.tower.Cohomology n ≃ₗ[k] (M.restrict ι).tower.Cohomology n`, in every degree `n`.
* `Split.trans`: split generation is transitive.
* `Coeff.restrictMap_comp_tot`: restricting in two steps is restricting along the composite.
* `Coeff.restrictMap_cohomology_bijective_of_le`: restriction to *any* full subcategory that
  contains a family of split generators is bijective on cohomology (two out of three).
* `Coeff.generatorsCohomologyEquiv`: two families of split generators give isomorphic
  cohomology.

Cones are not covered. The source of `Strict.Coeff` is a linear category (arrows closed of
degree `0`), in which a cone of an arrow is not defined; the transformation tower of bimodules
over a dg source does not exist yet (see `Lib/Strict/TowerCohomology.lean`). Morita invariance
for perfect hulls (node K.3m) needs that tower first.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam

variable {k : Type} [CommRing k]

/-! ### Maps of towers on cohomology -/

namespace Tower

variable {T T' T'' : Tower k}

/-- The identity map of a tower. -/
def Map.id (T : Tower k) : Map T T where
  f _ := LinearMap.id
  f_d _ _ := rfl
  f_δ _ _ := rfl
  f_deg _ _ _ hx := hx

/-- The composite of two maps of towers. -/
def Map.comp (G : Map T' T'') (F : Map T T') : Map T T'' where
  f s := G.f s ∘ₗ F.f s
  f_d s x := by simp only [LinearMap.comp_apply, F.f_d, G.f_d]
  f_δ s x := by simp only [LinearMap.comp_apply, F.f_δ, G.f_δ]
  f_deg s t x hx := G.f_deg s t _ (F.f_deg s t x hx)

theorem Map.mem_cycles (F : Map T T') {n : ℤ} {φ : T.Tot} (hφ : φ ∈ T.cycles n) :
    F.tot φ ∈ T'.cycles n := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hφ
  refine Submodule.mem_inf.mpr ⟨F.tot_mem h1, LinearMap.mem_ker.mpr ?_⟩
  rw [← F.tot_D, LinearMap.mem_ker.mp h2, map_zero]

/-- The induced map on homogeneous cycles. -/
def Map.cyclesMap (F : Map T T') (n : ℤ) : T.cycles n →ₗ[k] T'.cycles n :=
  F.tot.restrict fun _ hφ => F.mem_cycles hφ

@[simp] theorem Map.cyclesMap_coe (F : Map T T') (n : ℤ) (φ : T.cycles n) :
    (F.cyclesMap n φ : T'.Tot) = F.tot φ := rfl

theorem Map.boundaries_le (F : Map T T') (n : ℤ) :
    T.boundaries n ≤ (T'.boundaries n).comap (F.cyclesMap n) := by
  intro φ hφ
  obtain ⟨ψ, hψ, e⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hφ)
  refine Submodule.mem_comap.mpr (Submodule.mem_comap.mpr
    (Submodule.mem_map.mpr ⟨F.tot ψ, F.tot_mem hψ, ?_⟩))
  rw [← F.tot_D, e]
  rfl

/-- **The induced map on cohomology** of the product totalizations. -/
def Map.cohomology (F : Map T T') (n : ℤ) : T.Cohomology n →ₗ[k] T'.Cohomology n :=
  (T.boundaries n).mapQ (T'.boundaries n) (F.cyclesMap n) (F.boundaries_le n)

@[simp] theorem Map.cohomology_classOf (F : Map T T') (n : ℤ) (φ : T.cycles n) :
    F.cohomology n (T.classOf φ) = T'.classOf (F.cyclesMap n φ) := rfl

theorem Map.cohomology_id (T : Tower k) (n : ℤ) :
    (Map.id T).cohomology n = LinearMap.id := by
  ext c
  rfl

theorem Map.cohomology_comp (G : Map T' T'') (F : Map T T') (n : ℤ) :
    (G.comp F).cohomology n = G.cohomology n ∘ₗ F.cohomology n := by
  ext c
  rfl

/-- Injectivity on cohomology from the cocycle form: a cocycle whose image is a coboundary is a
coboundary. -/
theorem Map.cohomology_injective (F : Map T T') (n : ℤ)
    (h : ∀ φ ∈ T.totDeg n, T.D φ = 0 → ∀ ψ ∈ T'.totDeg (n - 1), F.tot φ = T'.D ψ →
      ∃ χ ∈ T.totDeg (n - 1), T.D χ = φ) :
    Function.Injective (F.cohomology n) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp φ.prop
  obtain ⟨ψ, hψ, e⟩ := (T'.classOf_eq_zero_iff (F.cyclesMap n φ)).mp hc
  obtain ⟨χ, hχ, e'⟩ := h φ h1 (LinearMap.mem_ker.mp h2) ψ hψ e.symm
  exact (T.classOf_eq_zero_iff φ).mpr ⟨χ, hχ, e'⟩

/-- Surjectivity on cohomology from the cocycle form: every cocycle of the target is, up to a
coboundary, the image of a cocycle. -/
theorem Map.cohomology_surjective (F : Map T T') (n : ℤ)
    (h : ∀ ψ ∈ T'.totDeg n, T'.D ψ = 0 → ∃ φ ∈ T.totDeg n, T.D φ = 0 ∧
      ∃ χ ∈ T'.totDeg (n - 1), F.tot φ = ψ + T'.D χ) :
    Function.Surjective (F.cohomology n) := by
  intro c
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp ψ.prop
  obtain ⟨φ, hφ, hD, χ, hχ, e⟩ := h ψ h1 (LinearMap.mem_ker.mp h2)
  refine ⟨T.classOf ⟨φ, Submodule.mem_inf.mpr ⟨hφ, LinearMap.mem_ker.mpr hD⟩⟩, ?_⟩
  change T'.classOf (F.cyclesMap n _) = T'.classOf ψ
  refine (T'.classOf_eq_iff _ _).mpr ⟨χ, hχ, ?_⟩
  change T'.D χ = F.tot φ - (ψ : T'.Tot)
  rw [e, add_sub_cancel_left]

end Tower

/-! ### Transitivity of split generation -/

variable {C : LinCat k} {u : C.Units} {I K : Type}

/-- **Split generation is transitive**: if `a` is a retract of a finite sum of objects `ι i`, and
each `ι i` is a retract of a finite sum of objects `κ m`, then so is `a`. -/
def Split.trans {ι : I → C.Obj} {κ : K → C.Obj} {a : C.Obj} (S : Split u ι a)
    (T : ∀ i, Split u κ (ι i)) : Split u κ a where
  J := Σ j : S.J, (T (S.g j)).J
  g x := (T (S.g x.1)).g x.2
  i x := C.comp _ _ _ ((T (S.g x.1)).i x.2) (S.i x.1)
  p x := C.comp _ _ _ (S.p x.1) ((T (S.g x.1)).p x.2)
  sum := by
    rw [Fintype.sum_sigma, ← S.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ j', C.comp a (κ ((T (S.g j)).g j')) a
            (C.comp _ _ _ (S.p j) ((T (S.g j)).p j'))
            (C.comp _ _ _ ((T (S.g j)).i j') (S.i j))
        = C.comp a (ι (S.g j)) a (S.p j)
            (C.comp a (ι (S.g j)) (ι (S.g j))
              (∑ j', C.comp _ _ _ ((T (S.g j)).p j') ((T (S.g j)).i j')) (S.i j)) := by
          simp only [map_sum, LinearMap.sum_apply, C.assoc]
      _ = C.comp a (ι (S.g j)) a (S.p j) (S.i j) := by rw [(T _).sum, u.one_comp]

/-- A splitting over `ι ∘ κ` of an object `ι j`, read in the full subcategory on `ι`. -/
abbrev Split.toFull {J : Type} {ι : J → C.Obj} {κ : K → J} {j : J}
    (S : Split u (ι ∘ κ) (ι j)) : Split (u.full ι) κ j where
  J := S.J
  g := S.g
  i := S.i
  p := S.p
  sum := S.sum

/-! ### Restriction on cohomology -/

namespace Fam

/-- Restricting in two steps is restricting along the composite. -/
theorem resIter_comp {J : Type} (W : Fam C) (ι : J → C.Obj) (κ : K → J) :
    ∀ s (m : K) (x : (W.iter s).X (ι (κ m))),
      resIter (W.res ι) κ s m (resIter W ι s (κ m) x) = resIter W (ι ∘ κ) s m x := by
  intro s
  induction s with
  | zero => exact fun _ _ => rfl
  | succ s ih => intro m x; funext m'; ext f : 1; exact ih m' _

end Fam

namespace Coeff

variable (M : Coeff C) {ι : I → C.Obj}

/-- **Generator reduction on cohomology**, in every degree: restriction to the full
subcategory on split generators is bijective on cohomology of the transformation tower. -/
theorem restrictMap_cohomology_bijective (hu : M.Unital u) (S : ∀ a, Split u ι a) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) :=
  ⟨Tower.Map.cohomology_injective _ n fun _ hφ hD _ hψ hR =>
      exists_primitive_of_restrict S hu hφ hD hψ hR,
    Tower.Map.cohomology_surjective _ n fun _ hψ hD => exists_cocycle_of_restrict S hu hψ hD⟩

/-- **Generator reduction**, as a linear equivalence of cohomology in every degree. -/
noncomputable def restrictCohomologyEquiv (hu : M.Unital u) (S : ∀ a, Split u ι a) (n : ℤ) :
    M.tower.Cohomology n ≃ₗ[k] (M.restrict ι).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (M.restrictMap_cohomology_bijective hu S n)

@[simp] theorem restrictCohomologyEquiv_apply (hu : M.Unital u) (S : ∀ a, Split u ι a) (n : ℤ)
    (c : M.tower.Cohomology n) :
    M.restrictCohomologyEquiv hu S n c = (M.restrictMap ι).cohomology n c := rfl

/-- Restricting in two steps is restricting along the composite, on totalizations. -/
theorem restrictMap_comp_tot (κ : K → I) (φ : M.tower.Tot) :
    ((M.restrict ι).restrictMap κ).tot ((M.restrictMap ι).tot φ) =
      (M.restrictMap (ι ∘ κ)).tot φ := by
  funext s m
  exact resIter_comp (M.B (ι (κ m))) ι κ s m (φ s (ι (κ m)))

/-- Restricting in two steps is restricting along the composite, on cohomology. -/
theorem restrictMap_comp_cohomology (κ : K → I) (n : ℤ) :
    ⇑(((M.restrict ι).restrictMap κ).cohomology n) ∘ ⇑((M.restrictMap ι).cohomology n) =
      ⇑((M.restrictMap (ι ∘ κ)).cohomology n) := by
  funext c
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (M.restrictMap_comp_tot κ φ))

/-- **Two out of three.** Restriction to any full subcategory `ι` that contains a family
`ι ∘ κ` of split generators of `C` is bijective on cohomology, in every degree. -/
theorem restrictMap_cohomology_bijective_of_le (hu : M.Unital u) (κ : K → I)
    (S : ∀ a, Split u (ι ∘ κ) a) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) := by
  have hC := M.restrictMap_cohomology_bijective hu S n
  have hI := (M.restrict ι).restrictMap_cohomology_bijective hu.restrict
    (fun i => (S (ι i)).toFull) n
  rw [← M.restrictMap_comp_cohomology κ n] at hC
  exact (Function.Bijective.of_comp_iff' hI _).mp hC

/-- **Transitivity.** If the objects `ι i` split-generate `C` and the objects `κ m`
split-generate every `ι i`, then restriction to `κ` is bijective on cohomology. -/
theorem restrictMap_cohomology_bijective_trans (hu : M.Unital u) {κ : K → C.Obj}
    (S : ∀ a, Split u ι a) (T : ∀ i, Split u κ (ι i)) (n : ℤ) :
    Function.Bijective ((M.restrictMap κ).cohomology n) :=
  M.restrictMap_cohomology_bijective hu (fun a => (S a).trans T) n

/-- **Independence of the generators.** Two families of split generators of `C` have
isomorphic transformation cohomology, in every degree. -/
noncomputable def generatorsCohomologyEquiv (hu : M.Unital u) (S : ∀ a, Split u ι a)
    {κ : K → C.Obj} (T : ∀ a, Split u κ a) (n : ℤ) :
    (M.restrict ι).tower.Cohomology n ≃ₗ[k] (M.restrict κ).tower.Cohomology n :=
  (M.restrictCohomologyEquiv hu S n).symm.trans (M.restrictCohomologyEquiv hu T n)

end Coeff

end ExoticS4.Strict
