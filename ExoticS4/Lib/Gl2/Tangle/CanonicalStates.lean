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

/-! ### Composites -/

open scoped Classical in
private theorem raises_iff {i j : D.complex.X.ι} {c : D.Crossing} : D.Raises i j c ↔
    D.bits i c = false ∧ D.bits j = Function.update (D.bits i) c true := by
  refine and_congr_right fun _ => ⟨fun h => funext fun x => ?_, fun h => ?_⟩
  · by_cases hx : x = c
    · rw [hx, Function.update_self, h.1]
    · rw [Function.update_of_ne hx, h.2 x hx]
  · rw [h]
    exact ⟨Function.update_self .., fun x hx => Function.update_of_ne hx ..⟩

open scoped Classical in
private theorem raises_iff' {i j : D.complex.X.ι} {c : D.Crossing} : D.Raises i j c ↔
    D.bits j c = true ∧ D.bits i = Function.update (D.bits j) c false := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₂, funext fun x => ?_⟩
    by_cases hx : x = c
    · rw [hx, Function.update_self, h₁]
    · rw [Function.update_of_ne hx, h₃ x hx]
  · rintro ⟨h₁, h₂⟩
    refine ⟨by rw [h₂, Function.update_self], h₁, fun x hx => ?_⟩
    rw [h₂, Function.update_of_ne hx]

private theorem term_eq (i j : D.complex.X.ι) (τ : D.smoothing.E → Bool) (c : D.Crossing) :
    D.term i j τ c = Web.chi (D.Raises i j c) * Koszul.edge D.Before D.base
      (fun c => saddleWeight P (D.pair c).1 (D.pair c).2 τ) (D.bits i) c :=
  mul_assoc _ _ _

open scoped Classical in
private theorem sum_term_left (v : D.complex.X.ι → R) (j : D.complex.X.ι)
    (τ : D.smoothing.E → Bool) (c : D.Crossing) :
    ∑ i, v i * D.term i j τ c = if D.bits j c then
      v (D.bits.symm (Function.update (D.bits j) c false)) * Koszul.edge D.Before D.base
        (fun c => saddleWeight P (D.pair c).1 (D.pair c).2 τ)
        (Function.update (D.bits j) c false) c else 0 := by
  rw [Finset.sum_eq_single (D.bits.symm (Function.update (D.bits j) c false))]
  · rw [term_eq, Equiv.apply_symm_apply]
    by_cases h : D.bits j c = true
    · rw [Web.chi_pos (raises_iff'.mpr ⟨h, Equiv.apply_symm_apply _ _⟩), one_mul, ite_eq_left h]
    · rw [Web.chi_neg fun g => h (raises_iff'.mp g).1, zero_mul, mul_zero, ite_eq_right h]
  · intro i _ hi
    rw [term_eq, Web.chi_neg fun g => hi ((Equiv.eq_symm_apply _).mpr (raises_iff'.mp g).2),
      zero_mul, mul_zero]
  · simp

open scoped Classical in
private theorem sum_term_right (u : D.complex.X.ι → R) (i : D.complex.X.ι)
    (τ : D.smoothing.E → Bool) (c : D.Crossing) :
    ∑ j, D.term i j τ c * u j = if D.bits i c then 0 else Koszul.edge D.Before D.base
      (fun c => saddleWeight P (D.pair c).1 (D.pair c).2 τ) (D.bits i) c *
        u (D.bits.symm (Function.update (D.bits i) c true)) := by
  rw [Finset.sum_eq_single (D.bits.symm (Function.update (D.bits i) c true))]
  · rw [term_eq]
    by_cases h : D.bits i c = true
    · rw [Web.chi_neg fun g => Bool.false_ne_true (g.1.symm.trans h), zero_mul, zero_mul,
        ite_eq_left h]
    · rw [Web.chi_pos (raises_iff.mpr ⟨Bool.eq_false_of_not_eq_true h,
        Equiv.apply_symm_apply _ _⟩), one_mul, ite_eq_right h]
  · intro j _ hj
    rw [term_eq, Web.chi_neg fun g => hj ((Equiv.eq_symm_apply _).mpr (raises_iff.mp g).2),
      zero_mul, zero_mul]
  · simp

private theorem cycle (φ : D.complex ⟶ E.complex) {σ : D.smoothing.E → Bool}
    (hσ : D.Canonical σ) (i : D.complex.X.ι) (j : E.complex.X.ι) (τ : E.smoothing.E → Bool) :
    ∑ c, ∑ m, entry φ.f i σ m τ * E.term m j τ c = 0 := by
  have h := congrArg (fun f => entry f i σ j τ) φ.comm
  simp only [entry_comp, hσ.d_left, zero_mul, Finset.sum_const_zero] at h
  rw [Finset.sum_comm, h, Finset.sum_eq_single τ]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, ← weight_eq_sum]
    by_cases hm : E.IsState m τ
    · rw [entry_d hm, Web.chi_pos rfl, one_mul]
    · rw [by_contra fun g => hm (isState_right g), zero_mul, zero_mul]
  · intro υ _ hυ
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : E.IsState m υ
    · rw [entry_d hm, Web.chi_neg hυ, zero_mul, mul_zero]
    · rw [by_contra fun g => hm (isState_right g), zero_mul]
  · simp

private theorem cocycle (ψ : E.complex ⟶ F.complex) {υ : F.smoothing.E → Bool}
    (hυ : F.Canonical υ) (l : F.complex.X.ι) (i : E.complex.X.ι) (τ : E.smoothing.E → Bool) :
    ∑ c, ∑ m, E.term i m τ c * entry ψ.f m τ l υ = 0 := by
  by_cases hi : E.IsState i τ
  · have h := congrArg (fun f => entry f i τ l υ) ψ.comm
    simp only [entry_comp, hυ.d_right, mul_zero, Finset.sum_const_zero] at h
    rw [Finset.sum_comm, ← h, Finset.sum_eq_single τ]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul, ← weight_eq_sum, entry_d hi, Web.chi_pos rfl, one_mul]
    · intro μ _ hμ
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [entry_d hi, Web.chi_neg hμ.symm, zero_mul, zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases hc : τ (E.pair c).1 = τ (E.pair c).2
    · by_cases hr : E.Raises i m c
      · rw [by_contra fun g => hi ((isState_raise hr hc).mp (isState_left g)), mul_zero]
      · rw [term_eq, Web.chi_neg hr, zero_mul, zero_mul]
    · rw [term, saddleWeight, Web.chi_neg hc, zero_mul, mul_zero, zero_mul]

/-- Intermediate states which are not canonical cancel between canonical states. -/
theorem sum_eq_zero_of_not_canonical (φ : D.complex ⟶ E.complex) (ψ : E.complex ⟶ F.complex)
    {σ : D.smoothing.E → Bool} {υ : F.smoothing.E → Bool} (hσ : D.Canonical σ)
    (hυ : F.Canonical υ) (i : D.complex.X.ι) (l : F.complex.X.ι) {τ : E.smoothing.E → Bool}
    (hτ : ¬E.Canonical τ) : ∑ j, entry φ.f i σ j τ * entry ψ.f j τ l υ = 0 := by
  classical
  obtain ⟨a, ha⟩ := not_forall.mp hτ
  have ha := not_not.mp ha
  rw [← Equiv.sum_comp E.bits.symm]
  refine Koszul.pairing_eq_zero E.Before E.base
    (fun c => saddleWeight P (E.pair c).1 (E.pair c).2 τ) (a := a) ?_
    (fun j => entry φ.f i σ (E.bits.symm j) τ) (fun j => entry ψ.f (E.bits.symm j) τ l υ)
    (fun j => ?_) fun j => ?_
  · rw [saddleWeight, Web.chi_pos ha, one_mul]
    exact Units.isUnit _
  · have h := cycle φ hσ i (E.bits.symm j) τ
    simpa only [sum_term_left (fun m => entry φ.f i σ m τ), Equiv.apply_symm_apply] using h
  · have h := cocycle ψ hυ l (E.bits.symm j) τ
    simpa only [sum_term_right (fun m => entry ψ.f m τ l υ), Equiv.apply_symm_apply] using h

open scoped Classical in
/-- Between canonical states, a composite is the sum over the canonical intermediate states. -/
theorem entry_comp_canonical (φ : D.complex ⟶ E.complex) (ψ : E.complex ⟶ F.complex)
    {σ : D.smoothing.E → Bool} {υ : F.smoothing.E → Bool} (hσ : D.Canonical σ)
    (hυ : F.Canonical υ) (i : D.complex.X.ι) (l : F.complex.X.ι) :
    entry (φ ≫ ψ).f i σ l υ =
      ∑ τ with E.Canonical τ, ∑ j, entry φ.f i σ j τ * entry ψ.f j τ l υ := by
  rw [Cx.comp_f, entry_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : E.Canonical τ
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, sum_eq_zero_of_not_canonical φ ψ hσ hυ i l h]

/-- Homotopic maps have equal entries between canonical states. -/
theorem entry_eq_of_homotopic {φ ψ : D.complex ⟶ E.complex} (h : Cx.Homotopic φ ψ)
    {σ : D.smoothing.E → Bool} {τ : E.smoothing.E → Bool} (hσ : D.Canonical σ)
    (hτ : E.Canonical τ) (i : D.complex.X.ι) (j : E.complex.X.ι) :
    entry φ.f i σ j τ = entry ψ.f i σ j τ := by
  obtain ⟨h⟩ := h
  have hadd (f g : D.complex.X ⟶ E.complex.X) :
      entry (f + g) i σ j τ = entry f i σ j τ + entry g i σ j τ := rfl
  rw [h.eq, hadd, hadd, entry_comp, entry_comp]
  simp only [hσ.d_left, hτ.d_right, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]

end ExoticS4.Gl2.Tangle.Diagram
