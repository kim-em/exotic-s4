/-
Paper X, Section 4 and Part III, Section 7: fibre-parallel curves, the annular category and
the arc group `PGL₂[[u]]`.
-/
module

public import ExoticS4.Lib.Gluing.Sweep
public import ExoticS4.Lib.ArcGroup.Jg

/-!
# The annular category (paper X, Sections 4 and 7)

`AnnularTheory k` is the structure parameter for the solid-torus (annular) link category of the
derived theory and its comparison with graded representations of the arc group
`J^g = {g ∈ GL₂[[u]] : det g constant}` and `J = PGL₂[[u]]` (Theorem 7.1). Blueprint nodes II.1-II.4 and III.2-III.11.

**Interface warnings.**
* Affine group schemes, their representation categories, Tannakian reconstruction and rational
  cohomology of the heart are not available; the groups `Π` and `J^g` are recorded through
  their groups of `k`-points. The arc group `PGL₂[[u]]` and its rational cohomology (Lemma 7.9)
  are genuine: see `ExoticS4.Lib.ArcGroup.Basic`.
* The structure is not tied to a `DerivedGluingTheory`: the latter only records closed cutting
  faces, and the solid torus is not one. The tie has to be the coend formula
  `Hom_T(x^P, x^Q) ≃ HH(B(P, Q))` of Claim 4.0 (X l.1752-1756), which needs Hochschild
  complexes of the disk categories of the local theory. Until then the structure documents
  the statements of Sections 4 and 7; it is not used in the proof of `Main.lean`.
-/

@[expose] public section

namespace ExoticS4

open Matrix

/-- **The annular theory** (nodes II.1-II.4, III.2-III.11). -/
structure AnnularTheory (k : Type) [Field k] where
  /-- The category of the solid torus, one colour, unlifted. -/
  Ann : DGCat k
  /-- The object `x^P` of parallel cores with signs `P` (`true` is the positive core `V`). -/
  core : List Bool → Ann.Obj
  /-- **Claim 4.0** (node II.1; X l.1742-1816): "parallel cores generate". -/
  cores_generate : Ann.Generates (Set.range core)
  /-- Claim 4.0 and **Proposition 7.2** (nodes II.1, III.2; X l.1742-1816, 3934-4201):
  "Hom cohomology is in `h ≤ 0`, `δ ≥ 0`". -/
  hom_h : ∀ P Q, (Ann.Hom (core P) (core Q)).CohHLE 0
  hom_delta : ∀ P Q, (Ann.Hom (core P) (core Q)).CohGE 0
  /-- Claim 4.0: "`H^{0,0}` has a basis of noncrossing matchings; the `(0,0)` category of
  powers of `V = x^+` is the tensor-power subcategory of `Rep(GL₂)`" (X l.1786-1806). -/
  end_rank : ∀ n : ℕ, Module.finrank k
    ↥((Ann.Hom (core (List.replicate n true)) (core (List.replicate n true))).Hdeg 0 0) =
      catalan n
  /-- The category of fibre-parallel curves in `S¹ × U`, `U` connected with boundary and
  `b₁(U) = g` (node II.2). -/
  surface : ℕ → DGCat k
  /-- Fibre-parallel curves. -/
  fibre : ∀ g, List Bool → (surface g).Obj
  /-- **Formula (4.1)** (node II.2; X l.1818-1832): `H^{0,0} Hom(A, B)` on `S¹ × U` is
  `(O(GL₂^g) ⊗ Hom_k(A, B))^{GL₂}`, and "Hom in `h ≤ 0`, `q ≥ 0`". Only the bounds are typed.
  Formula (4.2) (node II.3; X l.1836-1847), "the oppositely oriented torus pair `S¹ × γ` acts
  as `t = tr(M) tr(M⁻¹)`", is `PolygonModule.fin_torus` together with `sqTrace_eq`. -/
  formula_4_1 : ∀ g P Q, ((surface g).Hom (fibre g P) (fibre g Q)).CohHLE 0 ∧
    ∀ q : ℤ, q < 0 → ((surface g).Hom (fibre g P) (fibre g Q)).Hdeg 0 q = ⊥
  /-- The localized category of a product seam. -/
  seam : DGCat k
  /-- The vacuum of the seam. -/
  seamVac : seam.Obj
  /-- The `n`-th power of the fibre. -/
  fibrePow : ℕ → seam.Obj
  /-- **Lemma 4.1** (node II.4; X l.1856-1961): "After localizing free-leg traces at the pin:
  in a product seam ... every even power of the fibre is a `(0,0)` summand of a sum of
  vacua". -/
  lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac}
  /-- The shifted irreducible ("pure") labels, indexed by highest weight and determinant twist
  (node III.3). -/
  pure : ℕ × ℤ → Ann.Obj
  /-- **Proposition 7.3** (node III.3; X l.4202-4293): "Shifted irreducible labels are the
  simples of a bounded finite-length heart for `δ`". The finiteness conjunct makes the rank
  formula meaningful for `a ≠ b`: `Module.finrank` of an infinite-dimensional space is `0`, so
  without it the formula would not give `H_δ^0 Hom(pure a, pure b) = 0` (see
  `AnnularTheory.hom_pure_eq_bot`). -/
  prop_7_3 : ∀ a b, (Ann.Hom (pure a) (pure b)).CohGE 0 ∧
    Module.Finite k ↥((Ann.Hom (pure a) (pure b)).Hδ 0) ∧
    Module.finrank k ↥((Ann.Hom (pure a) (pure b)).Hδ 0) = if a = b then 1 else 0
  /-- The `k`-points of the Tannakian group `Π = GL₂ ⋉ U` of the heart (node III.4;
  X l.4294-4398; external: Deligne-Milne, Theorem 2.11). -/
  Pi : Type
  [piGroup : Group Pi]
  /-- The moving-wire homomorphism `ν^g : Π^g → J^g` on `k`-points (node III.4;
  X l.4363-4398), where `J^g(k) = {g ∈ GL₂(k[[u]]) : det g ∈ kˣ}` is
  `ArcGroup.constDetSubgroup k` (X l.3884). Lemma 7.4
  (node III.5; X l.4399-4470) says `ν^* : Ad^* → O(U)₂` is an isomorphism. -/
  nu : Pi →* ArcGroup.constDetSubgroup k
  /-- The Iwahori-type subgroup `I^g`, the preimage of the Borel, reconstructed from the
  radial-strand category (nodes III.6, III.7; Lemmas 7.5, 7.6, Proposition 7.7,
  X l.4471-4745). -/
  iwahori : Subgroup Pi
  /-- `I^g` is the preimage of the Borel subgroup under evaluation at `u = 0`: the elements
  whose image under `ν` has upper triangular constant term ("the subgroup of `Π` preserving that line", X l.4474; "the constant upper root
  group belongs to `I`", X l.4797-4801). Without
  this, `iwahori = ⊥` would make Lemma 7.8 vacuous (review `astra-review2.md`, finding 3). -/
  iwahori_eq : ∀ x : Pi, x ∈ iwahori ↔
    PowerSeries.constantCoeff ((nu x).val.val 1 0) = 0
  /-- The automorphism `σ` of `I` from the two placements (Proposition 7.7). -/
  sigma : iwahori →* iwahori
  /-- The constant of the affine Weyl element. -/
  weylConst : kˣ
  /-- **Lemma 7.8** (node III.8; X l.4755-4794): `ν(σ(x)) = w_c ν(x) w_c⁻¹` with
  `w_c = [[0, 1], [c u, 0]]`. "The equation holds on projective matrices over Laurent series"
  (X l.4761): it is an identity of matrices over `k[[u]]` up to a unit scalar `s`. -/
  lemma_7_8 : ∀ x : iwahori, ∃ s : (PowerSeries k)ˣ,
    (!![0, 1; PowerSeries.C (weylConst : k) * PowerSeries.X, 0] :
        Matrix (Fin 2) (Fin 2) (PowerSeries k)) * (nu x).val.val =
      (s : PowerSeries k) •
        ((nu (sigma x)).val.val * !![0, 1; PowerSeries.C (weylConst : k) * PowerSeries.X, 0])
  /-- Node III.9 (X l.4796-4808): `ν` is surjective onto `J^g` at each jet order. (The paper
  proves this for `P → J = PGL₂[[u]]`; the scalar torus gives the statement for `J^g`,
  X l.4919-4922. It would be false for all of `GL₂(k[[u]])`: `diag(1 + u, 1)` has nonconstant
  determinant.) -/
  nu_surjective : ∀ (N : ℕ) (g : ArcGroup.constDetSubgroup k), ∃ x : Pi, ∀ i j,
    PowerSeries.trunc N ((nu x).val.val i j) = PowerSeries.trunc N (g.val.val i j)
  /-- **Lemma 7.9** (node III.10; X l.4830-4913): `H^*(PGL₂[[u]], k) = k`. The cohomology is
  the Hochschild cohomology `ArcGroup.rationalCohomology` of the coordinate Hopf algebra
  `ArcGroup.PGL2Arc k` of the arc group with trivial coefficients; `H⁰ = k` is
  `ArcGroup.rationalCohomologyZeroIso`. Degree `2` is used in the conclusion of Theorem 7.1
  (X l.4915, via (7.5)) and degree `4` in Lemma 8.2 (X l.5053). This field does not depend on
  the other data of the structure: it is the `PGL₂` clause of
  `ArcGroup.CohomologyOfRankTwoArcs k`, supplied in characteristic zero by
  `ArcGroup.cohomologyOfRankTwoArcs` in `Reduction/RankTwoArcCohomology.lean`. -/
  lemma_7_9 : ArcGroup.PositiveCohomologyVanishes k (ArcGroup.PGL2Arc k)
  /-- **Theorem 7.1** (node III.11; X l.3883-3901, 4809-4826, 4915-4926): the heart is
  `Rep_gr(J^g)`, `J^g(A) = {g ∈ GL₂(A[[u]]) : det g ∈ Aˣ}`: "`K` is trivial, and the faithfully
  flat map `ν` is an isomorphism ... `ν^g` ... is an isomorphism as well" (X l.4918-4921). On
  `k`-points, `ν` is bijective. Injectivity together with `nu_surjective` would not be enough:
  `GL₂(k[u]) ⊆ J^g(k)` is injective and surjective at every jet order (review
  `astra-review2.md`, finding 3). -/
  thm_7_1_bijective : Function.Bijective nu
  /-- The defect `D = R(1)` of the derived comparison `L : D^b Rep_gr J → B` (X l.3890-3895).
  **Not yet tied to `Ann`**: the defining property `RL(X) ≃ D ⊗ X`, that is
  `Hom_B(L X, L Y) ≃ RHom_J(X, D ⊗ Y)`, needs the derived category of rational `J`-modules
  and is not typed. The fields below record only the consequences stated in Theorem 7.1, and
  are satisfied by `defect = 1`, `defectUnit = id` with the trivial action (review
  `astra-review2.md`, finding 3): they say nothing about `Ann` until that property is typed. -/
  defect : GComplex k
  /-- The unit `1 → D`. -/
  defectUnit : GComplex.Hom (GComplex.unit k) defect
  /-- Theorem 7.1: "`cofib(1 → D)` in `δ ≥ 2`". -/
  thm_7_1_cofib : (GComplex.cone defectUnit).CohGE 2
  /-- The action of `J(k) = PGL₂(k[[u]])` on the cohomology of the defect ("`D` has scalar
  degree zero", X l.3896, so `J^g` acts through `J`). As `k[[u]]` is local, the `k`-points of
  the group scheme `PGL₂[[u]]` are the quotient `GL₂(k[[u]]) / k[[u]]ˣ`. -/
  defectAct : Matrix.ProjGenLinGroup (Fin 2) (PowerSeries k) →* (defect.H ≃ₗ[k] defect.H)
  /-- The unit `1 → D` is `J`-equivariant for the trivial action on `1`: its image in
  cohomology is invariant. -/
  defectUnit_invariant : ∀ g c, defectAct g (defectUnit.mapH c) = defectUnit.mapH c
  /-- Theorem 7.1: "`(H²_δ D)^J = 0`" (X l.3895, 4923-4926). -/
  thm_7_1_invariants : ∀ x ∈ defect.Hδ 2, (∀ g, defectAct g x = x) → x = 0

attribute [instance] AnnularTheory.piGroup

/-- Proposition 7.3, consequence (X l.4202-4293): there are no degree-zero maps between
distinct pure labels. -/
theorem AnnularTheory.hom_pure_eq_bot {k : Type} [Field k] (T : AnnularTheory k) {a b : ℕ × ℤ}
    (hab : a ≠ b) : ((T.Ann.Hom (T.pure a) (T.pure b)).Hδ 0) = ⊥ := by
  obtain ⟨-, hfin, hrank⟩ := T.prop_7_3 a b
  simp only [hab, ↓reduceIte] at hrank
  exact Submodule.finrank_eq_zero.mp hrank

/-- **Construct node C9** (paper X, Sections 4 and 7): an annular theory exists. The statement
does not take a `DerivedGluingTheory`: an unused argument would not tie the two (review
`blueprint/astra-skeleton-review.md`, item 10; see the interface warnings above). -/
theorem exists_annularTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (AnnularTheory k) := by
  sorry

/-- Node III.8/III.9, matrix part (blueprint 4.1 item 8; X l.4755-4808): the affine Weyl element
conjugates the upper root group `1 + a uʲ E₁₂` to the lower root group `1 + c a u^{j+1} E₂₁`. -/
theorem weyl_conj_upper {k : Type} [Field k] (c a : k) (j : ℕ) :
    (!![0, 1; PowerSeries.C c * PowerSeries.X, 0] : Matrix (Fin 2) (Fin 2) (PowerSeries k)) *
        !![1, PowerSeries.C a * PowerSeries.X ^ j; 0, 1] =
      !![1, 0; PowerSeries.C (c * a) * PowerSeries.X ^ (j + 1), 1] *
        !![0, 1; PowerSeries.C c * PowerSeries.X, 0] := by
  have h : PowerSeries.C c * PowerSeries.X * (PowerSeries.C a * PowerSeries.X ^ j) =
      PowerSeries.C (c * a) * PowerSeries.X ^ (j + 1) := by
    rw [map_mul]
    ring
  simp [h]

end ExoticS4
