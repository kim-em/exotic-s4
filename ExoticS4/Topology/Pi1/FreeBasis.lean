module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.FinCases

/-!
# Theorem 2.2, second half, and Proposition 2.3: free basis and fillings

* `collapseEquiv`: a graph-of-groups presentation all of whose vertex generators die is free on
  the stable letters ("van Kampen leaves a free group with one generator per graph cycle").
* `meridianEquiv`, `meridianBasis`: the Nielsen basis change for the four meridian words.
* `normalClosure_meridianWord`, `fillingEquiv`: the filling relations.
* `normalClosure_selfCircles`, `KnotBarGroup`: the knot bars of §2.4.

See `ExoticS4.Topology.Pi1` for the summary of what is certified and what is assumed.
-/

@[expose] public section

namespace ExoticS4.Pi1

open FreeGroup

/-! ### Collapsing the vertex groups of a graph of groups -/

section Collapse

variable {α ι : Type*}

/-- Kill the vertex generators `α` and keep the stable letters `ι`. -/
abbrev killVertices : FreeGroup (α ⊕ ι) →* FreeGroup ι :=
  FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)

/-- Let `rels` be relators on vertex generators `α` and stable letters `ι`, each of which
becomes trivial in `F(ι)` when the vertex generators are deleted. (This holds for the standard
presentation of the fundamental group of a graph of groups: relators of vertex groups involve
no stable letter, and an edge relator reads `t a t⁻¹ a'⁻¹`, or `a a'⁻¹` on a tree edge, with
`a, a'` vertex words.) If every vertex generator is trivial in the presented group, then the
group is free on the stable letters. -/
noncomputable def collapseEquiv (rels : Set (FreeGroup (α ⊕ ι)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) :
    PresentedGroup rels ≃* FreeGroup ι :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup (f := Sum.elim (fun _ => 1) FreeGroup.of) hrel)
    (FreeGroup.lift fun i => PresentedGroup.of (Sum.inr i))
    (by
      ext x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [PresentedGroup.toGroup.of]
      cases x <;> simp [hV])
    (by
      ext i
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
      rw [PresentedGroup.toGroup.of]
      rfl)

@[simp]
theorem collapseEquiv_of_inr (rels : Set (FreeGroup (α ⊕ ι)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) (i : ι) :
    collapseEquiv rels hrel hV (PresentedGroup.of (Sum.inr i)) = FreeGroup.of i := by
  change PresentedGroup.toGroup hrel (PresentedGroup.of (Sum.inr i)) = FreeGroup.of i
  rw [PresentedGroup.toGroup.of]
  rfl

theorem collapseEquiv_mk_map (rels : Set (FreeGroup (α ⊕ ι)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1)
    (w : FreeGroup ι) :
    collapseEquiv rels hrel hV (PresentedGroup.mk rels (FreeGroup.map Sum.inr w)) = w := by
  have : ((collapseEquiv rels hrel hV).toMonoidHom.comp
      ((PresentedGroup.mk rels).comp (FreeGroup.map Sum.inr))) = MonoidHom.id _ := by
    ext i
    exact collapseEquiv_of_inr rels hrel hV i
  exact DFunLike.congr_fun this w

end Collapse

/-! ### The four meridians and the Nielsen basis change -/

/-- The four bars. The stable letter `t_ij` of the graph of spaces is transport from the lower
seam `i` across the bar `ij` to the higher seam `j`. -/
inductive Bar
  | b03 | b12 | b45 | b67
  deriving DecidableEq

open Bar

/-- The words of the four polygon meridians in the stable letters:
`(m₀, m₁, m₂, m₃) = (t₆₇ t₀₃, t₁₂⁻¹, t₆₇⁻¹, t₄₅⁻¹)`. -/
def meridianWord : Fin 4 → FreeGroup Bar
  | 0 => of b67 * of b03
  | 1 => (of b12)⁻¹
  | 2 => (of b67)⁻¹
  | 3 => (of b45)⁻¹

/-- The stable letters as words in the meridians. -/
def stableWord : Bar → FreeGroup (Fin 4)
  | b03 => of 2 * of 0
  | b12 => (of 1)⁻¹
  | b45 => (of 3)⁻¹
  | b67 => (of 2)⁻¹

/-- The Nielsen transformation carrying the standard basis to the four meridian words. -/
def meridianEquiv : FreeGroup (Fin 4) ≃* FreeGroup Bar :=
  MonoidHom.toMulEquiv (FreeGroup.lift meridianWord) (FreeGroup.lift stableWord)
    (by ext i; fin_cases i <;> simp [meridianWord, stableWord])
    (by ext t; cases t <;> simp [meridianWord, stableWord])

@[simp]
theorem meridianEquiv_of (j : Fin 4) : meridianEquiv (of j) = meridianWord j := by
  simp [meridianEquiv]

/-- **The four meridian words form a free basis of `F(t₀₃, t₁₂, t₄₅, t₆₇)`.** -/
def meridianBasis : FreeGroupBasis (Fin 4) (FreeGroup Bar) :=
  (FreeGroupBasis.ofFreeGroup (Fin 4)).map meridianEquiv

@[simp]
theorem meridianBasis_apply (j : Fin 4) : meridianBasis j = meridianWord j := by
  simp [meridianBasis]

/-- **Killing the four meridians kills the free group.** -/
theorem normalClosure_meridianWord : Subgroup.normalClosure (Set.range meridianWord) = ⊤ := by
  have hm : ∀ j, meridianWord j ∈ Subgroup.normalClosure (Set.range meridianWord) :=
    fun j => Subgroup.subset_normalClosure ⟨j, rfl⟩
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  cases t
  · have : (of b03 : FreeGroup Bar) = meridianWord 2 * meridianWord 0 := by simp [meridianWord]
    rw [this]; exact mul_mem (hm 2) (hm 0)
  · have : (of b12 : FreeGroup Bar) = (meridianWord 1)⁻¹ := by simp [meridianWord]
    rw [this]; exact inv_mem (hm 1)
  · have : (of b45 : FreeGroup Bar) = (meridianWord 3)⁻¹ := by simp [meridianWord]
    rw [this]; exact inv_mem (hm 3)
  · have : (of b67 : FreeGroup Bar) = (meridianWord 2)⁻¹ := by simp [meridianWord]
    rw [this]; exact inv_mem (hm 2)

/-- The group obtained by killing the four meridians is trivial. -/
theorem filled_eq_one (x : PresentedGroup (Set.range meridianWord)) : x = 1 := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [PresentedGroup.mk_eq_one_iff, normalClosure_meridianWord]
  trivial

/-- Adding the relations `m_j ^ d_j = 1` gives `⟨m₀, m₁, m₂, m₃ | m_j ^ d_j⟩`, the standard
presentation of the free product of the cyclic groups `ℤ / d_j` (with `ℤ / 0 = ℤ`). -/
noncomputable def fillingEquiv (d : Fin 4 → ℕ) :
    PresentedGroup (Set.range fun j => meridianWord j ^ d j) ≃*
      PresentedGroup (Set.range fun j => (of j : FreeGroup (Fin 4)) ^ d j) :=
  (QuotientGroup.congr _ _ meridianEquiv (by
    rw [Subgroup.map_normalClosure _ (meridianEquiv : FreeGroup (Fin 4) →* FreeGroup Bar)
      meridianEquiv.surjective, ← Set.range_comp]
    congr 2
    funext j
    simp)).symm

/-! ### The exterior group -/

section Exterior

variable {α : Type*}

/-- The `j`-th meridian in a group presented on vertex generators `α` and stable letters. -/
def exteriorMeridian (rels : Set (FreeGroup (α ⊕ Bar))) (j : Fin 4) : PresentedGroup rels :=
  PresentedGroup.mk rels (FreeGroup.map Sum.inr (meridianWord j))

variable (rels : Set (FreeGroup (α ⊕ Bar))) (hrel : ∀ r ∈ rels, killVertices r = 1)
  (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1)

/-- **Theorem 2.2 (algebraic core, second half).** If the exterior group has a
graph-of-groups presentation on vertex generators `α` and the four stable letters, and every
vertex generator is trivial, then the four meridians form a free basis. -/
noncomputable def exteriorBasis : FreeGroupBasis (Fin 4) (PresentedGroup rels) :=
  meridianBasis.map (collapseEquiv rels hrel hV).symm

theorem exteriorBasis_apply (j : Fin 4) :
    exteriorBasis rels hrel hV j = exteriorMeridian rels j := by
  simp only [exteriorBasis, FreeGroupBasis.map_apply, meridianBasis_apply]
  rw [MulEquiv.symm_apply_eq, exteriorMeridian, collapseEquiv_mk_map]

include hrel hV in
/-- **Proposition 2.3 (algebraic core).** Killing the four meridians kills the exterior
group. -/
theorem normalClosure_exteriorMeridian :
    Subgroup.normalClosure (Set.range (exteriorMeridian rels)) = ⊤ := by
  let e : FreeGroup Bar →* PresentedGroup rels := (collapseEquiv rels hrel hV).symm
  have he : Function.Surjective e := (collapseEquiv rels hrel hV).symm.surjective
  have h := congrArg (Subgroup.map e) normalClosure_meridianWord
  rw [Subgroup.map_normalClosure _ e he, ← Set.range_comp,
    Subgroup.map_top_of_surjective e he] at h
  convert h using 3
  funext j
  change _ = (collapseEquiv rels hrel hV).symm (meridianWord j)
  rw [eq_comm, MulEquiv.symm_apply_eq, exteriorMeridian, collapseEquiv_mk_map]

end Exterior

/-! ### Normal generation of bar groups -/

/-- A homomorphism that kills a normally generating set is trivial. In Theorem 2.2 this kills
the image of each bar group once the image of `π₁ O` is trivial. -/
theorem hom_eq_one_of_normalClosure {B G : Type*} [Group B] [Group G] (ψ : B →* G) {S : Set B}
    (hS : Subgroup.normalClosure S = ⊤) (h : ∀ s ∈ S, ψ s = 1) (x : B) : ψ x = 1 := by
  have : Subgroup.normalClosure S ≤ ψ.ker := Subgroup.normalClosure_le_normal h
  exact this (hS ▸ Subgroup.mem_top x)

/-- If `S` normally generates `H`, then the circle fiber together with `S` normally generates
`ℤ × H = π₁ (S¹ × H)`. -/
theorem normalClosure_circle_prod {H : Type*} [Group H] {S : Set H}
    (hS : Subgroup.normalClosure S = ⊤) :
    Subgroup.normalClosure (insert (Multiplicative.ofAdd (1 : ℤ), (1 : H))
      ((fun s => ((1 : Multiplicative ℤ), s)) '' S)) = ⊤ := by
  set N := Subgroup.normalClosure (insert (Multiplicative.ofAdd (1 : ℤ), (1 : H))
      ((fun s => ((1 : Multiplicative ℤ), s)) '' S)) with hN
  have h1 : ∀ n : Multiplicative ℤ, (n, (1 : H)) ∈ N := by
    intro n
    have : (n, (1 : H)) = (Multiplicative.ofAdd (1 : ℤ), (1 : H)) ^ (Multiplicative.toAdd n) := by
      refine Prod.ext ?_ ?_
      · simp [← ofAdd_zsmul]
      · simp
    rw [this]
    exact zpow_mem (Subgroup.subset_normalClosure (Set.mem_insert _ _)) _
  have h2 : ∀ h : H, ((1 : Multiplicative ℤ), h) ∈ N := by
    have : Subgroup.normalClosure S ≤ N.comap (MonoidHom.inr (Multiplicative ℤ) H) := by
      apply Subgroup.normalClosure_le_normal
      intro s hs
      exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)
    rw [hS] at this
    exact fun h => this (Subgroup.mem_top h)
  rw [eq_top_iff]
  rintro ⟨n, h⟩ -
  have : (n, h) = (n, (1 : H)) * ((1 : Multiplicative ℤ), h) := by simp
  rw [this]
  exact mul_mem (h1 n) (h2 h)

/-- **Proposition 2.3, knot bars (abstract form).** Let `H` be generated by the images of
`f : F(a, b) → H` and `g : π → H` with `f (a b) = g μ`, where `μ` normally generates `π`.
Then `a, b` normally generate `H`. -/
theorem normalClosure_selfCircles {H π : Type*} [Group H] [Group π]
    (f : FreeGroup (Fin 2) →* H) (g : π →* H) (μ : π)
    (hμ : Subgroup.normalClosure {μ} = ⊤) (hglue : f (of 0 * of 1) = g μ)
    (hgen : f.range ⊔ g.range = ⊤) :
    Subgroup.normalClosure {f (of 0), f (of 1)} = ⊤ := by
  have h0 : f (of 0) ∈ Subgroup.normalClosure {f (of 0), f (of 1)} :=
    Subgroup.subset_normalClosure (by simp)
  have h1 : f (of 1) ∈ Subgroup.normalClosure {f (of 0), f (of 1)} :=
    Subgroup.subset_normalClosure (by simp)
  have hf : f.range ≤ Subgroup.normalClosure {f (of 0), f (of 1)} := by
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    exacts [h0, h1]
  have hg : g.range ≤ Subgroup.normalClosure {f (of 0), f (of 1)} := by
    have : Subgroup.normalClosure {μ} ≤
        (Subgroup.normalClosure {f (of 0), f (of 1)}).comap g := by
      apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [SetLike.mem_coe, Subgroup.mem_comap, ← hglue, _root_.map_mul]
      exact mul_mem h0 h1
    rw [hμ] at this
    rintro _ ⟨x, rfl⟩
    exact this (Subgroup.mem_top x)
  exact eq_top_iff.mpr (hgen ▸ sup_le hf hg)

open Monoid.Coprod in
/-- The relator `a b = μ` of (2.6). -/
def knotBarRel (π : Type*) [Group π] (μ : π) : Monoid.Coprod (FreeGroup (Fin 2)) π :=
  inl (of 0 * of 1) * (inr μ)⁻¹

/-- The group `π₁ H(K) = F(a, b) *_{ab = μ} π₁ E(K)` of (2.6), for an abstract knot group `π`
with meridian `μ`. -/
abbrev KnotBarGroup (π : Type*) [Group π] (μ : π) : Type _ :=
  Monoid.Coprod (FreeGroup (Fin 2)) π ⧸ Subgroup.normalClosure {knotBarRel π μ}

/-- **Proposition 2.3, knot bars.** If the meridian `μ` normally generates the knot group `π`,
then the two self circles `a, b` normally generate `π₁ H(K)`. -/
theorem KnotBarGroup.normalClosure_selfCircles (π : Type*) [Group π] (μ : π)
    (hμ : Subgroup.normalClosure {μ} = ⊤) :
    Subgroup.normalClosure
      {(QuotientGroup.mk (Monoid.Coprod.inl (of 0)) : KnotBarGroup π μ),
        (QuotientGroup.mk (Monoid.Coprod.inl (of 1)) : KnotBarGroup π μ)} = ⊤ := by
  let N := Subgroup.normalClosure {knotBarRel π μ}
  refine ExoticS4.Pi1.normalClosure_selfCircles
    ((QuotientGroup.mk' N).comp Monoid.Coprod.inl) ((QuotientGroup.mk' N).comp Monoid.Coprod.inr)
    μ hμ ?_ ?_
  · have : (QuotientGroup.mk' N)
        (Monoid.Coprod.inl (of 0 * of 1) * (Monoid.Coprod.inr μ)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    rw [_root_.map_mul, _root_.map_inv, mul_inv_eq_one] at this
    exact this
  · rw [← Monoid.Coprod.range_eq, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective N

end ExoticS4.Pi1
