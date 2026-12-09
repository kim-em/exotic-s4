/- Canonical states of a diagram (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.KoszulCube

/-!
# Canonical states

A colouring of the arcs is canonical if the two arcs at every crossing have different colours, as
for the canonical generators of Lee homology. The differential vanishes on canonical states. In
the composite of two chain maps between canonical states, only canonical intermediate states
contribute.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Diagram
open Equiv CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C : Type}

/-- The two arcs at every crossing have different colours. -/
def Canonical (D : Diagram P k C) (σ : D.smoothing.E → Bool) : Prop :=
  ∀ c, σ (D.pair c).1 ≠ σ (D.pair c).2

variable [CommRing k] [Algebra k R] [Invertible (2 : R)] {D E F : Diagram P k C}

/-- The entry of a matrix of foams, in the arcs of the first smoothings. -/
def entry (f : D.complex.X ⟶ E.complex.X) (i : D.complex.X.ι) (σ : D.smoothing.E → Bool)
    (j : E.complex.X.ι) (τ : E.smoothing.E → Bool) : R :=
  (f i j).val (σ ∘ D.arcs i) (τ ∘ E.arcs j)

/-- The colouring is a state of the resolution. -/
def IsState (D : Diagram P k C) (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) : Prop :=
  (D.complex.X.X i).web.Adm (σ ∘ D.arcs i)

theorem isState_left {f : D.complex.X ⟶ E.complex.X} {i σ j τ} (h : entry f i σ j τ ≠ 0) :
    D.IsState i σ := ((f i j).property.supported _ _ h).1

theorem isState_right {f : D.complex.X ⟶ E.complex.X} {i σ j τ} (h : entry f i σ j τ ≠ 0) :
    E.IsState j τ := ((f i j).property.supported _ _ h).2.1

theorem entry_d {i j : D.complex.X.ι} {σ τ : D.smoothing.E → Bool} (h : D.IsState i σ) :
    entry D.complex.d i σ j τ = Web.chi (σ = τ) * D.weight i j σ := by
  have hc (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) :
      (σ ∘ D.arcs i) ∘ (D.arcs i).symm = σ := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rw [entry, D.d_entry i j _ _ h, hc, hc]

theorem entry_comp (f : D.complex.X ⟶ E.complex.X) (g : E.complex.X ⟶ F.complex.X)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) (l : F.complex.X.ι)
    (υ : F.smoothing.E → Bool) :
    entry (f ≫ g) i σ l υ = ∑ τ, ∑ j, entry f i σ j τ * entry g j τ l υ := by
  have hv {X Y : FoamCat P k C} {A : Type} (s : Finset A) (φ : A → (X ⟶ Y)) (σ : X.E → Bool)
      (τ : Y.E → Bool) : (∑ a ∈ s, φ a).val σ τ = ∑ a ∈ s, (φ a).val σ τ := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [Finset.sum_comm, entry, Mat_.comp_apply, hv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FoamCat.comp_val, Matrix.mul_apply]
  exact (Equiv.sum_comp ((E.arcs j).arrowCongr (Equiv.refl Bool)).symm _).symm

/-- The differential vanishes on canonical states. -/
theorem Canonical.weight {σ : D.smoothing.E → Bool} (h : D.Canonical σ) (i j : D.complex.X.ι) :
    D.weight i j σ = 0 := by
  rw [weight_eq_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [term, saddleWeight, Web.chi_neg (h c), zero_mul, mul_zero]

theorem Canonical.d_left {σ : D.smoothing.E → Bool} (h : D.Canonical σ) (i j : D.complex.X.ι)
    (τ : D.smoothing.E → Bool) : entry D.complex.d i σ j τ = 0 := by
  by_cases hs : D.IsState i σ
  · rw [entry_d hs, h.weight, mul_zero]
  · by_contra hn
    exact hs (isState_left hn)

theorem Canonical.d_right {τ : D.smoothing.E → Bool} (h : D.Canonical τ) (i j : D.complex.X.ι)
    (σ : D.smoothing.E → Bool) : entry D.complex.d i σ j τ = 0 := by
  by_cases hs : D.IsState i σ
  · rw [entry_d hs]
    by_cases hst : σ = τ
    · rw [hst, h.weight, mul_zero]
    · rw [Web.chi_neg hst, zero_mul]
  · by_contra hn
    exact hs (isState_left hn)

/-- Changing the smoothing at a crossing with equal colours preserves states. -/
theorem isState_raise {i j : D.complex.X.ι} {c : D.Crossing} (h : D.Raises i j c)
    {σ : D.smoothing.E → Bool} (hc : σ (D.pair c).1 = σ (D.pair c).2) :
    D.IsState j σ ↔ D.IsState i σ := by
  have hs (i : D.complex.X.ι) : D.IsState i σ ↔
      ∀ x, x ∉ Set.range D.smoothing.web.out →
        σ (((D.sites i).map fun p => swap p.1 p.2).prod (D.smoothing.web.next x)) = σ x := by
    obtain ⟨hn, ho, -⟩ := (relabel_eq_iff (X := D.complex.X.X i)
      (Y := D.smoothing.surgeries (D.sites i)) (D.arcs i)).mp (D.relabel_arcs i)
    constructor
    · intro g x hx
      obtain ⟨x, rfl⟩ := (D.arcs i).surjective x
      refine (congrArg σ (hn x)).trans (g x ?_)
      rintro ⟨c, rfl⟩
      exact hx ⟨c, ho c⟩
    · intro g x hx
      refine (congrArg σ (hn x)).symm.trans (g (D.arcs i x) ?_)
      rintro ⟨c, hc⟩
      exact hx ⟨c, (D.arcs i).injective ((ho c).symm.trans hc)⟩
  have hp : ((D.sites j).map fun p => swap p.1 p.2).prod =
      swap (D.pair c).1 (D.pair c).2 * ((D.sites i).map fun p => swap p.1 p.2).prod := by
    rw [sites_eq, sites_eq, List.map_map, List.map_map, ← List.prod_cons]
    change _ = (List.map ((fun p => swap p.1 p.2) ∘ D.pair)
      (c :: D.crossingList.filter (D.bits i))).prod
    refine List.Perm.prod_eq' (List.Perm.map _ ((List.perm_ext_iff_of_nodup
      (D.nodup_crossingList.filter _) (List.nodup_cons.mpr
        ⟨by simp [h.1], D.nodup_crossingList.filter _⟩)).mpr fun x => ?_))
      (List.pairwise_map.mpr (List.pairwise_of_forall fun c c' => D.swap_commute c c'))
    rw [List.mem_filter, List.mem_cons, List.mem_filter]
    by_cases hx : x = c
    · simp [hx, h.2.1, D.mem_crossingList]
    · simp [hx, h.2.2 x hx]
  rw [hs, hs, hp]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [Perm.mul_apply, Web.apply_swap_of_eq hc]

end ExoticS4.Gl2.Tangle.Diagram
