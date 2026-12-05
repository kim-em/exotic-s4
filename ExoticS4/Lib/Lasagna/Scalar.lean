/-
The scalar lasagna algebra: a non-zero lasagna algebra, as a consistency check of the axioms.
-/
module

public import ExoticS4.Lib.Lasagna.Module

/-!
# The scalar lasagna algebra

`LasagnaAlgebra.scalar k` assigns the ground ring `k` to every framed link and evaluates a
lasagna diagram to the product of its labels. It satisfies every axiom of `LasagnaAlgebra`, its
value on the empty link is spanned by the non-zero evaluation of the empty diagram, and so
`LasagnaTheory.scalar k` is a lasagna theory.

This is **not** Khovanov homology and is not used by the headline. Its purpose is to show that
the axioms of `LasagnaAlgebra` and `LasagnaTheory`, including `LasagnaTheory.empty_ne_zero`, are
consistent and are not satisfied only by the zero theory. The lasagna algebra of Khovanov
homology (Morrison-Walker-Wedrich Theorems 1.1, 4.4 and 5.2) is node `C5a` of `PLAN.md`.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff
open Metric Set Filter

variable (k : Type) [CommRing k]

omit [CommRing k] in
private theorem label_eq_of_tag_eq {W W' : Type}
    [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    {F : Filling (fun _ => k) W o c} {F' : Filling (fun _ => k) W' o' c'} {i : Fin F.n}
    {j : Fin F'.n} (h : F'.tag j = F.tag i) : F'.label j = F.label i :=
  congrArg (fun t : (Σ _ : FramedLink, k) => t.2) h

/-- **The scalar lasagna algebra**: every link has homology `k`, and a lasagna diagram
evaluates to the product of its labels. -/
noncomputable def LasagnaAlgebra.scalar : LasagnaAlgebra k where
  H _ := k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  ev G := ∏ i, G.label i
  ev_update_add G i v w := by
    classical
    change ∏ j, Function.update G.label i (v + w) j =
      ∏ j, Function.update G.label i v j + ∏ j, Function.update G.label i w j
    simp only [Finset.prod_update_of_mem (Finset.mem_univ i)]
    ring
  ev_update_smul G i a v := by
    classical
    change ∏ j, Function.update G.label i (a • v) j = a • ∏ j, Function.update G.label i v j
    simp only [Finset.prod_update_of_mem (Finset.mem_univ i), smul_eq_mul]
    ring
  ev_isotopic G G' := by
    rintro ⟨-, e, -, htag, -⟩
    exact Fintype.prod_equiv e _ _ fun i => (label_eq_of_tag_eq k (htag i)).symm
  ev_radial G v := by
    rintro ⟨h, r, -, htag, -⟩
    have : Unique (Fin G.n) := by rw [h]; infer_instance
    rw [Fintype.prod_subsingleton _ (⟨0, by omega⟩ : Fin G.n)]
    exact congrArg (fun t : (Σ _ : FramedLink, k) => t.2) htag
  ev_subst G i G₀ G' _ := by
    classical
    rintro ⟨e, hl, hr, -⟩ hev
    change ∏ j, G₀.label j = G.label i at hev
    change ∏ j, G'.label j = ∏ j, G.label j
    rw [Fintype.prod_equiv e G'.label
      (Sum.elim (fun j : {j : Fin G.n // j ≠ i} => G.label j) fun j => G₀.label j) (fun j => by
        obtain ⟨x, rfl⟩ := e.symm.surjective j
        rcases x with x | x
        · simpa using label_eq_of_tag_eq k (hl x).1
        · simpa using label_eq_of_tag_eq k (hr x).1),
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hev, ← Finset.prod_subtype (Finset.univ.erase i) (by simp) G.label,
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem LasagnaAlgebra.scalar_ev_emptyBall :
    (LasagnaAlgebra.scalar k).ev (Filling.emptyBall (LasagnaAlgebra.scalar k).H) = (1 : k) :=
  Fin.prod_univ_zero (M := k) fun i => (Filling.emptyBall (fun _ : FramedLink => k)).label i

/-- **The scalar lasagna theory**: a lasagna theory with non-zero modules, which shows that the
fields of `LasagnaTheory` are consistent. It is not the Khovanov theory. -/
noncomputable def LasagnaTheory.scalar (K : Type) [Field K] : LasagnaTheory K where
  algebra := LasagnaAlgebra.scalar K
  span_empty v := ⟨(v : K), by
    rw [LasagnaAlgebra.scalar_ev_emptyBall]
    exact (mul_one (M := K) v).symm⟩
  empty_ne_zero := by
    rw [LasagnaAlgebra.scalar_ev_emptyBall]
    exact one_ne_zero (α := K)

end ExoticS4
