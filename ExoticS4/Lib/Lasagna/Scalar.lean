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

/-- The scalar algebra is concentrated in homological degree zero (F l.203–207). -/
def LasagnaAlgebra.scalarGrade (h : ℤ) : Submodule k k := if h = 0 then ⊤ else ⊥

open LasagnaAlgebra (scalarGrade)

open Lasagna.SignedInputs

private theorem scalar_signed_product {B : Type} [Fintype B]
    (degree : B → ℤ) (labels : B → k) (h : ∀ j, labels j ∈ scalarGrade k (degree j))
    (a b : B → ℕ) :
    ((signOfPositions degree a b : ℤ) : k) • (∏ j, labels j) = ∏ j, labels j := by
  by_cases hz : ∀ j, degree j = 0
  · have hs : signOfPositions degree a b = 1 := by
      apply Finset.prod_eq_one
      intro p _
      exact p.ind fun x y => by simp [pairSignOfPositions, hz]
    simp [hs]
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have hj0 : labels j = 0 := by simpa [scalarGrade, hj] using h j
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, smul_zero]

private theorem scalar_isotopic {ℓ : FramedLink} {G G' : BallFilling (fun _ => k) ℓ}
    {Φ e} (h : G.IsotopicAlong G' Φ e) : ∏ i, G.label i = ∏ i, G'.label i :=
  Fintype.prod_equiv e _ _ fun i => (label_eq_of_tag_eq k (h.2.1 i)).symm

private theorem scalar_subst {ℓ : FramedLink} {G G' : BallFilling (fun _ => k) ℓ}
    {i : Fin G.n} {G₀ : BallFilling (fun _ => k) (G.link i)} {e}
    (h : G.IsSubstAlong i G₀ G' e) :
    ∏ j, G'.label j =
      ∏ j, (Sum.elim (fun j : {j : Fin G.n // j ≠ i} => G.label j) G₀.label) j :=
  Fintype.prod_equiv e _ _ fun j => by
    obtain ⟨x, rfl⟩ := e.symm.surjective j
    rcases x with x | x
    · simpa using label_eq_of_tag_eq k (h.1 x).1
    · simpa using label_eq_of_tag_eq k (h.2.1 x).1

private theorem scalar_subst_prod {ℓ : FramedLink} {G : BallFilling (fun _ => k) ℓ}
    {i : Fin G.n} {G₀ : BallFilling (fun _ => k) (G.link i)}
    (hv : ∏ j, G₀.label j = G.label i) :
    ∏ j, (Sum.elim (fun j : {j : Fin G.n // j ≠ i} => G.label j) G₀.label) j =
      ∏ j, G.label j := by
  classical
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hv]
  rw [← Finset.prod_subtype (Finset.univ.erase i) (by simp) G.label,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- **The scalar lasagna algebra**: every link has homology `k`, and a lasagna diagram
evaluates to the product of its labels. -/
noncomputable def LasagnaAlgebra.scalar : LasagnaAlgebra k where
  H _ := k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grade _ := scalarGrade k
  grade_internal _ := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro h
      by_cases hh : h = 0
      · subst h
        simp [scalarGrade]
      · simp [scalarGrade, hh]
    · exact top_unique (by simpa [scalarGrade] using le_iSup (scalarGrade k) (0 : ℤ))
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
  ev_isotopic G G' ε h := by
    cases h with
    | ordered h _ => simpa using scalar_isotopic k h
    | homogeneous h deg hd =>
      rw [← scalar_isotopic k h, scalar_signed_product k deg G.label hd]
  ev_radial G v := by
    rintro ⟨h, r, -, htag, -⟩
    have : Unique (Fin G.n) := by rw [h]; infer_instance
    rw [Fintype.prod_subsingleton _ (⟨0, by omega⟩ : Fin G.n)]
    exact congrArg (fun t : (Σ _ : FramedLink, k) => t.2) htag
  ev_subst G i G₀ G' ε _ hs hv := by
    cases hs with
    | ordered hs =>
      obtain ⟨e, _, h⟩ := hs
      simpa [scalar_subst k h] using (scalar_subst_prod k hv).symm
    | homogeneous h outer inner ho hi =>
      rw [scalar_subst k h, scalar_signed_product k _ _ (Sum.rec (fun j => ho j.val) hi)]
      exact (scalar_subst_prod k hv).symm
  ev_mem_grade G deg hd := by
    by_cases hz : ∀ j, deg j = 0
    · simp [scalarGrade, hz]
    · obtain ⟨j, hj⟩ := not_forall.mp hz
      have hj0 : G.label j = 0 := by simpa [scalarGrade, hj] using hd j
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0]
      exact Submodule.zero_mem _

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
