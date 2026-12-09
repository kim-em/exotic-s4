/- Parallel strands are a unit for vertical composition (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrands
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack

/-!
# Parallel strands are a unit for vertical composition

Composing with parallel strands above or below a diagram inserts one arc at each boundary cut.
The resulting recut commutes with the signed differential, for any finite set of cuts.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory MovieTool Equiv

variable {C : Type}

/-- The web of parallel strands. -/
def strandsWeb (C : Type) : Web C C := ⟨1, Function.Embedding.refl C⟩

/-- The old arc whose colour each arc carries after all strands are cut. -/
def unitSource {E : Type} (outer : C → Bool) (V : Web C E) : C ⊕ E → E
  | .inl c => if outer c then V.out c else V.next (V.out c)
  | .inr x => x

section Web
variable [Fintype C] {E : Type} (V : Web C E) (s : C → Bool)

/-- The arcs of the parallel strands and of the diagram. -/
def unitLabels (C E : Type) [Fintype C] : (Finset.univ : Finset C) ⊕ E ≃ C ⊕ E :=
  sumCongr (subtypeUnivEquiv Finset.mem_univ) (Equiv.refl E)

private theorem notMem_univ {p : E} (hp : p ∉ Set.range V.out) :
    ¬ ∃ c : (Finset.univ : Finset C), V.out c = p := fun ⟨c, hc⟩ => hp ⟨c, hc⟩

/-- Parallel strands above a web cut all its strands. -/
theorem cut_above : (V.cutStrands Finset.univ s).relabel (unitLabels C E) =
    web s (strandsWeb C) V := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · rcases x with c | p
    · exact (web_next_upper s (strandsWeb C) V c).symm
    · change unitLabels C E ((V.cutStrands Finset.univ s).next (.inr p)) = _
      by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        rw [V.cutStrands_next_out Finset.univ s ⟨c, Finset.mem_univ c⟩]
        exact (web_next_lower s (strandsWeb C) V c).symm
      · rw [V.cutStrands_next_of_notMem _ _ (notMem_univ V hp)]
        exact (web_next_inr s (strandsWeb C) V p hp).symm
  · change unitLabels C E ((V.cutStrands Finset.univ s).out c) = _
    by_cases h : s c = true
    · rw [V.cutStrands_out_inl _ _ (Finset.mem_univ c) h, web_out_top _ _ _ h]
      rfl
    · rw [V.cutStrands_out_inr _ _ fun h' => h h'.2, web_out_bottom _ _ _ h]
      rfl

/-- Parallel strands below a web cut all its strands. -/
theorem cut_below : (V.cutStrands Finset.univ fun c => !s c).relabel
    ((unitLabels C E).trans (sumComm C E)) = web s V (strandsWeb C) := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · rcases x with p | c
    · change sumComm C E (unitLabels C E
        ((V.cutStrands Finset.univ fun c => !s c).next (.inr p))) = _
      by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        rw [V.cutStrands_next_out Finset.univ _ ⟨c, Finset.mem_univ c⟩]
        exact (web_next_upper s V (strandsWeb C) c).symm
      · rw [V.cutStrands_next_of_notMem _ _ (notMem_univ V hp)]
        exact (web_next_inl s V (strandsWeb C) p hp).symm
    · exact (web_next_lower s V (strandsWeb C) c).symm
  · change sumComm C E (unitLabels C E ((V.cutStrands Finset.univ fun c => !s c).out c)) = _
    by_cases h : s c = true
    · rw [V.cutStrands_out_inr _ _ fun h' => by simp [h] at h', web_out_top _ _ _ h]
      rfl
    · rw [V.cutStrands_out_inl _ _ (Finset.mem_univ c) (by simpa using h),
        web_out_bottom _ _ _ h]
      rfl

private theorem cutSource_eq (outer : C → Bool) :
    V.cutStrandsSource Finset.univ outer = unitSource outer V ∘ unitLabels C E := by
  funext x
  rcases x with c | x <;> rfl

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [Fintype C] [DecidableEq C]
  (s : C → Bool)

/-- Parallel strands with no quantum shift. -/
def strands : FoamCat P k C := ⟨C, strandsWeb C, 0⟩

theorem above_object (X : FoamCat P k C) :
    (⟨C ⊕ X.E, (X.web.cutStrands Finset.univ s).relabel (unitLabels C X.E), X.shift⟩ :
      FoamCat P k C) = object s strands X := by
  simp only [cut_above, object, strands, zero_add]

theorem below_object (X : FoamCat P k C) :
    (⟨X.E ⊕ C, (X.web.cutStrands Finset.univ fun c => !s c).relabel
      ((unitLabels C X.E).trans (sumComm C X.E)), X.shift⟩ : FoamCat P k C) =
      object s X strands := by
  simp only [cut_below, object, strands, add_zero]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Inserting parallel strands above a resolution is a finite recut. -/
theorem exists_above (X : FoamCat P k C) : ∃ r : FoamCat.WebRecut X (object s strands X),
    FoamCat.IsPullback r.iso.hom (unitSource s X.web ∘ (Equiv.refl (C ⊕ X.E)).symm) ∧
    ∀ σ, X.web.Adm σ → (web s (strandsWeb C) X.web).Adm (σ ∘ unitSource s X.web) := by
  obtain ⟨r, hr, ha⟩ := X.exists_cutStrands Finset.univ s
  rw [cutSource_eq] at hr ha
  refine ⟨r.then ((FoamCat.WebRecut.relabel (X.cutStrands Finset.univ s)
    (unitLabels C X.E)).then (.identify (above_object s X))),
    hr.relabel (unitLabels C X.E) (above_object s X) ha, fun σ hσ => ?_⟩
  rw [← cut_above, Web.relabel_adm]
  exact ha σ hσ

omit [DecidableEq C] in
private theorem belowLabels_comp {E : Type} (outer : C → Bool) (V : Web C E) :
    (unitSource outer V ∘ (sumComm C E).symm) ∘ (unitLabels C E).trans (sumComm C E) =
      unitSource outer V ∘ unitLabels C E :=
  funext fun x => congrArg (unitSource outer V)
    ((sumComm C E).symm_apply_apply (unitLabels C E x))

/-- Inserting parallel strands below a resolution is a finite recut. -/
theorem exists_below (X : FoamCat P k C) : ∃ r : FoamCat.WebRecut X (object s X strands),
    FoamCat.IsPullback r.iso.hom (unitSource (fun c => !s c) X.web ∘ (sumComm C X.E).symm) ∧
    ∀ σ, X.web.Adm σ → (web s X.web (strandsWeb C)).Adm
      (σ ∘ unitSource (fun c => !s c) X.web ∘ (sumComm C X.E).symm) := by
  obtain ⟨r, hr, ha⟩ := X.exists_cutStrands Finset.univ fun c => !s c
  rw [cutSource_eq, ← belowLabels_comp] at hr ha
  refine ⟨r.then ((FoamCat.WebRecut.relabel (X.cutStrands Finset.univ fun c => !s c)
    ((unitLabels C X.E).trans (sumComm C X.E))).then (.identify (below_object s X))),
    hr.relabel ((unitLabels C X.E).trans (sumComm C X.E)) (below_object s X) ha,
    fun σ hσ => ?_⟩
  rw [← cut_below, Web.relabel_adm]
  exact ha σ hσ

/-- The recut inserting parallel strands above a resolution. -/
def aboveTerm (X : FoamCat P k C) : FoamCat.WebRecut X (object s strands X) :=
  (exists_above s X).choose

/-- The recut inserting parallel strands below a resolution. -/
def belowTerm (X : FoamCat P k C) : FoamCat.WebRecut X (object s X strands) :=
  (exists_below s X).choose

omit [Fintype C] [DecidableEq C] in
/-- A foam commutes with inserted strands when the new differential is the old one beside an
identity on the strands. -/
private theorem unit_comm (outer : C → Bool) {X X' Y Y' : FoamCat P k C}
    (e : C ⊕ X.E ≃ Y.E) (e' : C ⊕ X'.E ≃ Y'.E) (f : X ⟶ X') (g : Y ⟶ Y') (t : X ⟶ Y)
    (t' : X' ⟶ Y') (ht : FoamCat.IsPullback t (unitSource outer X.web ∘ e.symm))
    (ht' : FoamCat.IsPullback t' (unitSource outer X'.web ∘ e'.symm))
    (h : ∀ σ τ, X.web.Adm σ → g.val (σ ∘ unitSource outer X.web ∘ e.symm) τ =
      Web.chi (∀ c, σ (unitSource outer X.web (.inl c)) = τ (e' (.inl c))) *
        f.val σ (τ ∘ e' ∘ Sum.inr)) :
    f ≫ t' = t ≫ g := by
  apply FoamCat.hom_ext
  ext σ τ
  have hl : (f ≫ t').val σ τ =
      Web.chi (∀ c, σ (unitSource outer X.web (.inl c)) = τ (e' (.inl c))) *
        f.val σ (τ ∘ e' ∘ Sum.inr) := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ e' ∘ Sum.inr), ht', mul_comm]
    · by_cases hf : f.val σ (τ ∘ e' ∘ Sum.inr) = 0
      · rw [hf, mul_zero, mul_zero]
      · obtain ⟨-, h₂, ho, hi⟩ := f.property.supported _ _ hf
        have hb (c : C) : σ (unitSource outer X.web (.inl c)) =
            (τ ∘ e' ∘ Sum.inr) (unitSource outer X'.web (.inl c)) := by
          simp only [unitSource]
          split
          · exact congrFun ho c
          · exact congrFun hi c
        congr 2
        refine propext ((and_iff_right h₂).trans ⟨fun hτ c => ?_, fun hc => ?_⟩)
        · rw [hb c]
          conv_rhs => rw [hτ]
          exact congrArg (fun x => (τ ∘ e' ∘ Sum.inr) (unitSource outer X'.web x))
            (e'.symm_apply_apply (.inl c)).symm
        · funext y
          obtain ⟨x, rfl⟩ := e'.surjective y
          change _ = (τ ∘ e' ∘ Sum.inr) (unitSource outer X'.web (e'.symm (e' x)))
          rw [e'.symm_apply_apply]
          rcases x with c | x
          · exact (hc c).symm.trans (hb c)
          · rfl
    · intro ρ _ hρ
      have hn : ¬ (X'.web.Adm ρ ∧ τ = ρ ∘ unitSource outer X'.web ∘ e'.symm) := fun h => hρ (by
        funext x
        rw [h.2]
        exact congrArg (fun y => ρ (unitSource outer X'.web y)) (e'.symm_apply_apply (.inr x)).symm)
      rw [ht', Web.chi_neg hn, mul_zero]
    · simp
  have hr : (t ≫ g).val σ τ =
      Web.chi (X.web.Adm σ) * g.val (σ ∘ unitSource outer X.web ∘ e.symm) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply,
      Finset.sum_eq_single (σ ∘ unitSource outer X.web ∘ e.symm), ht]
    · congr 2
      exact propext (and_iff_left rfl)
    · intro ρ _ hρ
      rw [ht, Web.chi_neg fun h => hρ h.2, zero_mul]
    · simp
  rw [hl, hr]
  by_cases hσ : X.web.Adm σ
  · rw [Web.chi_pos hσ, one_mul, h σ τ hσ]
  · rw [Web.chi_neg hσ, zero_mul]
    by_cases hf : f.val σ (τ ∘ e' ∘ Sum.inr) = 0
    · rw [hf, mul_zero]
    · exact (hσ (f.property.supported _ _ hf).1).elim

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem strands_proj (σ τ : C → Bool) :
    ((strands (P := P) (k := k) (C := C)).web.proj σ τ : R) = Web.chi (∀ c, σ c = τ c) := by
  by_cases h : σ = τ
  · subst h
    have h : (strands (P := P) (k := k) (C := C)).web.Adm σ := fun p hp => (hp ⟨p, rfl⟩).elim
    rw [Web.proj_apply_self, Web.chi_pos h, Web.chi_pos fun _ => rfl]
  · rw [Web.proj_apply_ne _ h, Web.chi_neg fun hc => h (funext hc)]

private theorem strands_id : ((𝟙 (Diagram.flat (strands (P := P) (k := k) (C := C))).complex.X :
    (Diagram.flat strands).complex.X ⟶ (Diagram.flat strands).complex.X) () ()).val =
      (strands (P := P) (k := k) (C := C)).web.proj := by
  erw [Mat_.id_apply_self]
  rfl

private theorem strands_sgn :
    ((Diagram.flat (strands (P := P) (k := k) (C := C))).complex.sgn () ()).val =
    (strands (P := P) (k := k) (C := C)).web.proj := by
  have h : (Diagram.flat (strands (P := P) (k := k) (C := C))).complex.deg () = 0 := rfl
  simp only [Cx.sgn, h, Int.negOnePow_zero, one_smul]
  exact strands_id

/-- Inserting strands above a resolution commutes with every signed edge (F l.1272–1283). -/
theorem above_edge (D : Diagram P k C) (i j : D.complex.X.ι) :
    D.complex.d i j ≫ (aboveTerm s (D.complex.X.X j)).iso.hom =
      (aboveTerm s (D.complex.X.X i)).iso.hom ≫
        (stack s (.flat strands) D).complex.d ((), i) ((), j) := by
  refine unit_comm s (Y := object s strands (D.complex.X.X i))
    (Y' := object s strands (D.complex.X.X j)) (Equiv.refl _) (Equiv.refl _) _ _ _ _
    (exists_above s _).choose_spec.1
    (exists_above s _).choose_spec.1 fun σ τ h => ?_
  have ha := (exists_above s (D.complex.X.X i)).choose_spec.2 σ h
  refine (stack_d_entry s (.flat strands) D ((), i) ((), j) _ _ ha).trans ?_
  unfold entry
  dsimp only
  rw [strands_sgn, strands_proj]
  refine (congrArg (· + _) (zero_mul _)).trans ((zero_add _).trans ?_)
  rfl

/-- Inserting strands below a resolution commutes with every signed edge (F l.1272–1283). -/
theorem below_edge (D : Diagram P k C) (i j : D.complex.X.ι) :
    D.complex.d i j ≫ (belowTerm s (D.complex.X.X j)).iso.hom =
      (belowTerm s (D.complex.X.X i)).iso.hom ≫
        (stack s D (.flat strands)).complex.d (i, ()) (j, ()) := by
  refine unit_comm (fun c => !s c) (Y := object s (D.complex.X.X i) strands)
    (Y' := object s (D.complex.X.X j) strands) (sumComm _ _) (sumComm _ _) _ _ _ _
    (exists_below s _).choose_spec.1
    (exists_below s _).choose_spec.1 fun σ τ h => ?_
  have ha := (exists_below s (D.complex.X.X i)).choose_spec.2 σ h
  refine (stack_d_entry s D (.flat strands) (i, ()) (j, ()) _ _ ha).trans ?_
  unfold entry
  dsimp only
  rw [strands_id, strands_proj]
  refine (congrArg (_ + ·) (mul_zero _)).trans ((add_zero _).trans ((mul_comm _ _).trans ?_))
  rfl

/-- Parallel strands above a diagram are a unit for vertical composition. -/
def unitAbove (D : Diagram P k C) :
    CubeRecut D.complex (stack s (.flat strands) D).complex where
  vertex := (Equiv.punitProd D.complex.X.ι).symm
  term i := aboveTerm s (D.complex.X.X i)
  degree i := zero_add (D.complex.deg i)
  edge := above_edge s D

/-- Parallel strands below a diagram are a unit for vertical composition. -/
def unitBelow (D : Diagram P k C) :
    CubeRecut D.complex (stack s D (.flat strands)).complex where
  vertex := (Equiv.prodPUnit D.complex.X.ι).symm
  term i := belowTerm s (D.complex.X.X i)
  degree i := add_zero (D.complex.deg i)
  edge := below_edge s D

end ExoticS4.Gl2.Tangle.Vertical
