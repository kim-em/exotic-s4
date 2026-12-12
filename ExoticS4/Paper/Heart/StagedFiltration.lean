/-
Refining a filtration by filtered stages (X l.6975-6984, 7061-7063, 7565-7567).
-/
module

public import ExoticS4.Paper.Heart.PerverseSorting
public import ExoticS4.Lib.Homological.DGCat.ConeOctahedron

/-!
# Filtrations by filtered stages

The filtrations of Lemma X:11.4 are not written with simple factors. They come from the cube
of resolutions: "A switch replaces a through smoothing by the other smoothing. […] every
switched state has smaller width after discarding contractibles" (X 6975–6978), and each
state is then filtered by simples: "All higher quantum layers come from smaller-width states,
and filtering their powers by simples cannot increase width" (X 7061–7063). This file proves
the refinement:
a filtration whose stages are themselves filtered by shifted simples is a filtration by
shifted simples, with the sum of the factor multisets.

* `SimpleFiltration.append`: if a submodule `N` of `M` has factors `l₁` and the quotient has
  factors `l₂`, then `M` has factors `l₁ + l₂`. The proof is the octahedron
  (`LeftModule.coneOctahedron`).
* `StagedFiltration`, `StagedFiltration.simpleFiltration`: the iterated form.
* `StagedFiltration.exists_factors`: when the factors of one stage are a multiset `t` of
  simples of width `W` and simples of smaller width, and the simples of every other stage
  have smaller width, the result has the shape consumed by
  `SimpleFiltration.cone_ofElement_of_filtration` and by `CrossingStep.pos`.

Since the factors are unsorted, no order of the states is needed. In particular the
homological order of the cube plays no role in the composition factors.
-/

@[expose] public noncomputable section

namespace ExoticS4

namespace DGCat

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

namespace SimpleFiltration

variable {l l₁ l₂ : Multiset (ShiftLabel ι)} {e e' : ℤ} {M N : P.LeftModule}

/-- The bound of an unsorted filtration plays no role. -/
theorem bound_irrelevant (F : SimpleFiltration L false l e M) :
    SimpleFiltration L false l e' M := by
  induction F generalizing e' with
  | zero h => exact .zero h
  | step t ψ _ _ ih => exact .step t ψ (fun hf => absurd hf Bool.false_ne_true) ih
  | mono _ _ ih => exact ih

/-- **Refinement.** If the source of `φ : N → M` has factors `l₁` and the cone of `φ` has
factors `l₂`, then `M` has factors `l₁ + l₂`. -/
theorem append (φ : N.Hom M) (F₁ : SimpleFiltration L false l₁ e N)
    (F₂ : SimpleFiltration L false l₂ e (LeftModule.cone φ)) :
    SimpleFiltration L false (l₁ + l₂) e M := by
  induction F₁ generalizing M l₂ with
  | zero h =>
    rw [zero_add]
    exact F₂.of_quasiIso' (LeftModule.coneIncl φ) (LeftModule.coneIncl_quasiIso_of_acyclic φ h)
  | step t ψ _ _ ih =>
    rw [Multiset.cons_add]
    refine .step t (φ.comp ψ) (fun hf => absurd hf Bool.false_ne_true) ?_
    exact ih (LeftModule.conePush ψ φ)
      (F₂.bound_irrelevant.of_quasiIso' (LeftModule.coneOctahedron ψ φ)
        (LeftModule.coneOctahedron_quasiIso ψ φ))
  | mono _ _ ih => exact (ih φ F₂.bound_irrelevant).bound_irrelevant

end SimpleFiltration

variable (L) in
/-- **A finite filtration whose stages are filtered by shifted simples**: the list of the
factor multisets of the stages, first stage a submodule. -/
inductive StagedFiltration : List (Multiset (ShiftLabel ι)) → P.LeftModule → Prop
  | nil {M : P.LeftModule} (h : ∀ c, (M.obj c).Acyclic) : StagedFiltration [] M
  | cons {N M : P.LeftModule} {l : Multiset (ShiftLabel ι)}
      {ls : List (Multiset (ShiftLabel ι))} (φ : N.Hom M)
      (hN : SimpleFiltration L false l 0 N) (hQ : StagedFiltration ls (LeftModule.cone φ)) :
      StagedFiltration (l :: ls) M

namespace StagedFiltration

variable {ls : List (Multiset (ShiftLabel ι))} {M : P.LeftModule}

/-- A filtration by filtered stages is a filtration by shifted simples. -/
theorem simpleFiltration (F : StagedFiltration L ls M) (e : ℤ) :
    SimpleFiltration L false ls.sum e M := by
  induction F with
  | nil h => exact .zero h
  | cons φ hN _ ih =>
    rw [List.sum_cons]
    exact SimpleFiltration.append φ hN.bound_irrelevant ih

theorem exists_mem_of_mem_sum {α : Type} {x : α} {ms : List (Multiset α)} (hx : x ∈ ms.sum) :
    ∃ m ∈ ms, x ∈ m := by
  induction ms with
  | nil => simp at hx
  | cons m ms ih =>
    rw [List.sum_cons, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact ⟨m, List.mem_cons_self, hx⟩
    · obtain ⟨m', hm', hxm'⟩ := ih hx
      exact ⟨m', List.mem_cons_of_mem _ hm', hxm'⟩

/-- **The shape of the cube of resolutions** (X 6975–6979, 7061–7063). The stages are indexed
by a list of states. The factors of one state `s₀` (the all-through state) are a multiset `t`
of simples of width `W` and a multiset `rest` of simples of smaller width ("The quotient
`∇(r)/L(r)` has smaller weights since the top factor occurs once"), and the simples of every
other state `s` have width at most `width s < W` ("every switched state has smaller width",
"filtering their powers by simples cannot increase width"). Then the module has a filtration
by shifted simples with factors `t` and factors of width less than `W`. -/
theorem exists_factors {σ : Type} [DecidableEq σ] (states : List σ) (s₀ : σ)
    (fac : σ → Multiset (ShiftLabel ι)) (t rest : Multiset (ShiftLabel ι)) (w : ι → ℕ)
    (width : σ → ℕ) (W : ℕ) (hs : states.count s₀ = 1) (h₀ : fac s₀ = t + rest)
    (hrest : ∀ x ∈ rest, w x.1 < W)
    (hfac : ∀ s ∈ states, s ≠ s₀ → ∀ x ∈ fac s, w x.1 ≤ width s)
    (hwidth : ∀ s ∈ states, s ≠ s₀ → width s < W)
    (F : StagedFiltration L (states.map fac) M) (e : ℤ) :
    SimpleFiltration L false (t + (rest + ((states.erase s₀).map fac).sum)) e M ∧
      ∀ x ∈ rest + ((states.erase s₀).map fac).sum, w x.1 < W := by
  have hmem : s₀ ∈ states := List.count_pos_iff.mp (by omega)
  refine ⟨?_, fun x hx => ?_⟩
  · have hperm : (states.map fac).Perm (fac s₀ :: (states.erase s₀).map fac) :=
      ((List.perm_cons_erase hmem).map fac)
    have hsum : (states.map fac).sum = t + (rest + ((states.erase s₀).map fac).sum) := by
      rw [hperm.sum_eq, List.sum_cons, h₀, add_assoc]
    exact hsum ▸ F.simpleFiltration e
  · rcases Multiset.mem_add.1 hx with hx | hx
    · exact hrest x hx
    · obtain ⟨m, hm, hxm⟩ := exists_mem_of_mem_sum hx
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hm
      have hne : s ≠ s₀ := by
        rintro rfl
        have := List.count_erase_self (a := s) (l := states)
        have hc : 0 < (states.erase s).count s := List.count_pos_iff.mpr hs'
        omega
      have hs'' : s ∈ states := List.mem_of_mem_erase hs'
      exact (hfac s hs'' hne x hxm).trans_lt (hwidth s hs'' hne)

end StagedFiltration

end DGCat

end ExoticS4
