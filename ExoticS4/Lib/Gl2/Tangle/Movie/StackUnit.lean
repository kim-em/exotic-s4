/- Stacking with parallel strands (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrand
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackAssoc
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.StackAssoc

/-!
# Parallel strands are a unit for stacking

Stacking three parallel strands above or below a diagram inserts one arc at each of its three
boundary cuts. The resulting recut commutes with the signed differential.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory MovieTool Equiv

/-- Cut all three strands. The new arc carries the outgoing end at the cuts `0` and `1` when
`above` holds, and at the cut `2` otherwise. -/
def cutThree {E : Type} [DecidableEq E] (above : Bool) (V : Web (Fin 3) E) :
    Web (Fin 3) (Option (Option (Option E))) :=
  ((V.cutStrand 0 above).cutStrand 1 above).cutStrand 2 (!above)

/-- The arcs of the parallel strands and of the diagram. -/
def unitLabels (E : Type) : Option (Option (Option E)) ≃ Fin 3 ⊕ E where
  toFun
    | none => .inl 2
    | some none => .inl 1
    | some (some none) => .inl 0
    | some (some (some x)) => .inr x
  invFun
    | .inl 0 => some (some none)
    | .inl 1 => some none
    | .inl 2 => none
    | .inr x => some (some (some x))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (c | x)
    · fin_cases c <;> rfl
    · rfl

/-- The web of three parallel strands. -/
def strandsWeb : Web (Fin 3) (Fin 3) := ⟨1, Function.Embedding.refl (Fin 3)⟩

section Web
variable {E : Type} [DecidableEq E] (V : Web (Fin 3) E) (above : Bool)

private theorem first_out {c : Fin 3} (hc : c ≠ 0) :
    (V.cutStrand 0 above).out c = some (V.out c) := V.cutStrand_out_of_ne above hc

private theorem second_out : ((V.cutStrand 0 above).cutStrand 1 above).out 2 =
    some (some (V.out 2)) := by
  rw [Web.cutStrand_out_of_ne _ _ (by decide), first_out V above (by decide)]

private theorem first_next {p : E} (h : p ≠ V.out 0) :
    (V.cutStrand 0 above).next (some p) = some (V.next p) := V.cutStrand_next_of_ne 0 above h

private theorem second_next {p : Option E} (h : p ≠ some (V.out 1)) :
    ((V.cutStrand 0 above).cutStrand 1 above).next (some p) =
      some ((V.cutStrand 0 above).next p) :=
  Web.cutStrand_next_of_ne _ 1 above (by rwa [first_out V above (by decide)])

private theorem third_next {p : Option (Option E)} (h : p ≠ some (some (V.out 2))) :
    (cutThree above V).next (some p) =
      some (((V.cutStrand 0 above).cutStrand 1 above).next p) :=
  Web.cutStrand_next_of_ne _ 2 _ (by rwa [second_out])

omit [DecidableEq E] in
private theorem out_ne {c d : Fin 3} (h : c ≠ d) : V.out c ≠ V.out d := V.out.injective.ne h

private theorem cutThree_next_new (c : Fin 3) :
    (cutThree above V).next ((unitLabels E).symm (.inl c)) =
      (unitLabels E).symm (.inr (V.next (V.out c))) := by
  fin_cases c
  · change (cutThree above V).next (some (some none)) = some (some (some _))
    rw [third_next _ _ (by simp), second_next _ _ (by simp), Web.cutStrand_next_none]
    rfl
  · change (cutThree above V).next (some none) = some (some (some _))
    rw [third_next _ _ (by simp), Web.cutStrand_next_none, first_out _ _ (by decide),
      first_next _ _ (out_ne V (by decide))]
    rfl
  · change (cutThree above V).next none = some (some (some _))
    rw [cutThree, Web.cutStrand_next_none, second_out, second_next _ _
      (by simp), first_next _ _ (out_ne V (by decide))]
    rfl

private theorem cutThree_next_out (c : Fin 3) :
    (cutThree above V).next ((unitLabels E).symm (.inr (V.out c))) =
      (unitLabels E).symm (.inl c) := by
  fin_cases c
  · change (cutThree above V).next (some (some (some (V.out 0)))) = some (some none)
    rw [third_next _ _ (by simp), second_next _ _
      (by simp), Web.cutStrand_next_out]
  · change (cutThree above V).next (some (some (some (V.out 1)))) = some none
    rw [third_next _ _ (by simp),
      ← first_out V above (by decide : (1 : Fin 3) ≠ 0), Web.cutStrand_next_out]
  · change (cutThree above V).next (some (some (some (V.out 2)))) = none
    rw [← second_out V above, cutThree, Web.cutStrand_next_out]

private theorem cutThree_next_internal (p : E) (hp : p ∉ Set.range V.out) :
    (cutThree above V).next ((unitLabels E).symm (.inr p)) =
      (unitLabels E).symm (.inr (V.next p)) := by
  have h (c : Fin 3) : p ≠ V.out c := fun h => hp ⟨c, h.symm⟩
  change (cutThree above V).next (some (some (some p))) = some (some (some _))
  rw [third_next _ _ (by simpa using h 2), second_next _ _ (by simpa using h 1),
    first_next _ _ (h 0)]

private theorem cutThree_out (c : Fin 3) :
    (cutThree above V).out c = (unitLabels E).symm
      (if (c = 2) = (above = true) then .inr (V.out c) else .inl c) := by
  fin_cases c
  · change (cutThree above V).out 0 = _
    rw [cutThree, Web.cutStrand_out_of_ne _ _ (by decide),
      Web.cutStrand_out_of_ne _ _ (by decide), Web.cutStrand_out_self]
    cases above <;> simp [unitLabels]
  · change (cutThree above V).out 1 = _
    rw [cutThree, Web.cutStrand_out_of_ne _ _ (by decide), Web.cutStrand_out_self,
      first_out _ _ (by decide)]
    cases above <;> simp [unitLabels]
  · change (cutThree above V).out 2 = _
    rw [cutThree, Web.cutStrand_out_self, second_out]
    cases above <;> simp [unitLabels]

/-- Parallel strands stacked above a web cut its three strands. -/
theorem cutThree_above : (cutThree true V).relabel (unitLabels E) = stackWeb strandsWeb V := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · change unitLabels E ((cutThree true V).next ((unitLabels E).symm x)) = _
    rcases x with c | p
    · rw [cutThree_next_new, apply_symm_apply]
      exact (stackWeb_next_upper strandsWeb V c).symm
    · by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        rw [cutThree_next_out, apply_symm_apply]
        exact (stackWeb_next_lower strandsWeb V c).symm
      · rw [cutThree_next_internal _ _ _ hp, apply_symm_apply]
        exact (stackWeb_next_internal_lower strandsWeb V p hp).symm
  · change unitLabels E ((cutThree true V).out c) = _
    rw [cutThree_out, apply_symm_apply]
    fin_cases c <;> simp [stackWeb_out, strandsWeb]

/-- Parallel strands stacked below a web cut its three strands. -/
theorem cutThree_below : (cutThree false V).relabel ((unitLabels E).trans (sumComm (Fin 3) E)) =
    stackWeb V strandsWeb := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · change sumComm (Fin 3) E (unitLabels E ((cutThree false V).next
      ((unitLabels E).symm ((sumComm (Fin 3) E).symm x)))) = _
    rcases x with p | c
    · change sumComm (Fin 3) E (unitLabels E ((cutThree false V).next
        ((unitLabels E).symm (.inr p)))) = _
      by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        rw [cutThree_next_out, apply_symm_apply]
        exact (stackWeb_next_upper V strandsWeb c).symm
      · rw [cutThree_next_internal _ _ _ hp, apply_symm_apply]
        exact (stackWeb_next_internal V strandsWeb p hp).symm
    · change sumComm (Fin 3) E (unitLabels E ((cutThree false V).next
        ((unitLabels E).symm (.inl c)))) = _
      rw [cutThree_next_new, apply_symm_apply]
      exact (stackWeb_next_lower V strandsWeb c).symm
  · change sumComm (Fin 3) E (unitLabels E ((cutThree false V).out c)) = _
    rw [cutThree_out, apply_symm_apply]
    fin_cases c <;> simp [stackWeb_out, strandsWeb]

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The old arc whose colour each arc carries after the three strands are cut. -/
def unitSource {E : Type} (above : Bool) (V : Web (Fin 3) E) : Fin 3 ⊕ E → E
  | .inl c => if (c = 2) = (above = true) then V.next (V.out c) else V.out c
  | .inr x => x

private theorem cutThree_source {E : Type} [DecidableEq E] (above : Bool) (V : Web (Fin 3) E) :
    V.cutSource 0 above ∘ (V.cutStrand 0 above).cutSource 1 above ∘
      ((V.cutStrand 0 above).cutStrand 1 above).cutSource 2 (!above) =
      unitSource above V ∘ unitLabels E := by
  funext x
  rcases x with _ | _ | _ | x
  · cases above
    · simp [Web.cutSource, unitSource, unitLabels, second_out]
    · simp only [Function.comp_apply, Web.cutSource, Option.elim, Bool.not_true,
        second_out]
      rw [second_next _ _ (by simp), first_next _ _ (out_ne _ (by decide))]
      simp [unitSource, unitLabels]
  · cases above
    · simp only [Function.comp_apply, Web.cutSource, Option.elim, id,
        first_out _ _ (by decide : (1 : Fin 3) ≠ 0)]
      simp only [Bool.false_eq_true, ite_false]
      rw [first_next _ _ (out_ne _ (by decide))]
      simp [unitSource, unitLabels]
    · simp [Web.cutSource, unitSource, unitLabels, first_out]
  · cases above <;> simp [Web.cutSource, unitSource, unitLabels]
  · rfl

/-- Cut the three strands of a resolution. -/
def cutThreeRecut (above : Bool) (X : FoamCat P k (Fin 3)) :
    FoamCat.WebRecut X ⟨Option (Option (Option X.E)), cutThree above X.web, X.shift⟩ :=
  (X.cutRecut 0 above).then (((X.cutStrand 0 above).cutRecut 1 above).then
    (((X.cutStrand 0 above).cutStrand 1 above).cutRecut 2 (!above)))

private theorem cutThreeRecut_val (above : Bool) (X : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (cutThreeRecut above X).iso.hom
      (unitSource above X.web ∘ unitLabels X.E) := by
  have h := (FoamCat.isPullback_cutRecut X 0 above).comp
    ((FoamCat.isPullback_cutRecut (X.cutStrand 0 above) 1 above).comp
      (FoamCat.isPullback_cutRecut ((X.cutStrand 0 above).cutStrand 1 above) 2 (!above))
      fun σ hσ => Web.cutStrand_adm _ _ _ hσ) fun σ hσ => Web.cutStrand_adm _ _ _ hσ
  exact (congrArg (FoamCat.IsPullback _) (cutThree_source above X.web)).mp h

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Cutting the strands gives the stack below parallel strands, with the same shift. -/
theorem above_object (X : FoamCat P k (Fin 3)) :
    (⟨Fin 3 ⊕ X.E, (cutThree true X.web).relabel (unitLabels X.E), X.shift⟩ :
      FoamCat P k (Fin 3)) = stackObject strands X := by
  simp only [cutThree_above, stackObject, strands, zero_add]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Cutting the strands gives the stack above parallel strands, with the same shift. -/
theorem below_object (X : FoamCat P k (Fin 3)) :
    (⟨X.E ⊕ Fin 3, (cutThree false X.web).relabel
      ((unitLabels X.E).trans (sumComm (Fin 3) X.E)), X.shift⟩ : FoamCat P k (Fin 3)) =
      stackObject X strands := by
  simp only [cutThree_below, stackObject, strands, add_zero]
  rfl

/-- The recut inserting parallel strands above a resolution. -/
def aboveTerm (X : FoamCat P k (Fin 3)) : FoamCat.WebRecut X (stackObject strands X) :=
  (cutThreeRecut true X).then ((FoamCat.WebRecut.relabel
    (⟨Option (Option (Option X.E)), cutThree true X.web, X.shift⟩ : FoamCat P k (Fin 3))
      (unitLabels X.E)).then (.identify (above_object X)))

/-- The recut inserting parallel strands below a resolution. -/
def belowTerm (X : FoamCat P k (Fin 3)) : FoamCat.WebRecut X (stackObject X strands) :=
  (cutThreeRecut false X).then ((FoamCat.WebRecut.relabel
    (⟨Option (Option (Option X.E)), cutThree false X.web, X.shift⟩ : FoamCat P k (Fin 3))
      ((unitLabels X.E).trans (sumComm (Fin 3) X.E))).then (.identify (below_object X)))

private theorem cutThree_adm {E : Type} [DecidableEq E] (above : Bool)
    (V : Web (Fin 3) E) {σ : E → Bool} (h : V.Adm σ) :
    (cutThree above V).Adm (σ ∘ unitSource above V ∘ unitLabels E) := by
  have h₃ := Web.cutStrand_adm _ 2 (!above)
    (Web.cutStrand_adm _ 1 above (Web.cutStrand_adm V 0 above h))
  rw [← cutThree_source]
  exact h₃

private theorem relabel_identify_val {X : FoamCat P k (Fin 3)} {E F : Type} [Fintype E]
    [DecidableEq E] [Fintype F] [DecidableEq F] {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {n l : ℤ} (e : E ≃ F) (h : (⟨F, W.relabel e, n⟩ : FoamCat P k (Fin 3)) = ⟨F, V, l⟩)
    (t : X ⟶ (⟨E, W, n⟩ : FoamCat P k (Fin 3))) (m : F → X.E)
    (ht : FoamCat.IsPullback t (m ∘ e)) (ha : ∀ σ, X.web.Adm σ → W.Adm (σ ∘ m ∘ e)) :
    FoamCat.IsPullback (Y := ⟨F, V, l⟩)
      (t ≫ ((⟨E, W, n⟩ : FoamCat P k (Fin 3)).relabelIso e).hom ≫ eqToHom h) m := by
  cases h
  rw [eqToHom_refl, Category.comp_id]
  have hc := ht.comp (FoamCat.isPullback_relabel (⟨E, W, n⟩ : FoamCat P k (Fin 3)) e) ha
  have hm : (m ∘ e) ∘ e.symm = m := by
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact (congrArg (FoamCat.IsPullback _) hm).mp hc

private theorem aboveTerm_val (X : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (aboveTerm X).iso.hom
      (unitSource true X.web ∘ (Equiv.refl (Fin 3 ⊕ X.E)).symm) :=
  relabel_identify_val (unitLabels X.E) (above_object X) _ _ (cutThreeRecut_val true X)
    fun _ h => cutThree_adm true X.web h

private theorem belowLabels_comp {E : Type} (V : Web (Fin 3) E) :
    (unitSource false V ∘ (sumComm (Fin 3) E).symm) ∘
      (unitLabels E).trans (sumComm (Fin 3) E) = unitSource false V ∘ unitLabels E :=
  funext fun x => congrArg (unitSource false V)
    ((sumComm (Fin 3) E).symm_apply_apply (unitLabels E x))

private theorem belowTerm_val (X : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (belowTerm X).iso.hom
      (unitSource false X.web ∘ (sumComm (Fin 3) X.E).symm) := by
  have hm := belowLabels_comp X.web
  refine relabel_identify_val ((unitLabels X.E).trans (sumComm (Fin 3) X.E)) (below_object X) _ _
    ((congrArg (FoamCat.IsPullback _) hm).mpr (cutThreeRecut_val false X)) fun σ h => ?_
  rw [hm]
  exact cutThree_adm false X.web h

/-- A foam commutes with inserted strands when the new differential is the old one beside an
identity on the strands. -/
private theorem unit_comm (above : Bool) {X X' Y Y' : FoamCat P k (Fin 3)}
    (e : Fin 3 ⊕ X.E ≃ Y.E) (e' : Fin 3 ⊕ X'.E ≃ Y'.E) (f : X ⟶ X') (g : Y ⟶ Y') (t : X ⟶ Y)
    (t' : X' ⟶ Y') (ht : FoamCat.IsPullback t (unitSource above X.web ∘ e.symm))
    (ht' : FoamCat.IsPullback t' (unitSource above X'.web ∘ e'.symm))
    (h : ∀ σ τ, X.web.Adm σ → g.val (σ ∘ unitSource above X.web ∘ e.symm) τ =
      Web.chi (∀ c, σ (unitSource above X.web (.inl c)) = τ (e' (.inl c))) *
        f.val σ (τ ∘ e' ∘ Sum.inr)) :
    f ≫ t' = t ≫ g := by
  apply FoamCat.hom_ext
  ext σ τ
  have hl : (f ≫ t').val σ τ =
      Web.chi (∀ c, σ (unitSource above X.web (.inl c)) = τ (e' (.inl c))) *
        f.val σ (τ ∘ e' ∘ Sum.inr) := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ e' ∘ Sum.inr), ht', mul_comm]
    · by_cases hf : f.val σ (τ ∘ e' ∘ Sum.inr) = 0
      · rw [hf, mul_zero, mul_zero]
      · obtain ⟨-, h₂, ho, hi⟩ := f.property.supported _ _ hf
        have hb (c : Fin 3) : σ (unitSource above X.web (.inl c)) =
            (τ ∘ e' ∘ Sum.inr) (unitSource above X'.web (.inl c)) := by
          simp only [unitSource]
          split
          · exact congrFun hi c
          · exact congrFun ho c
        congr 2
        refine propext ((and_iff_right h₂).trans ⟨fun hτ c => ?_, fun hc => ?_⟩)
        · rw [hb c]
          conv_rhs => rw [hτ]
          exact congrArg (fun x => (τ ∘ e' ∘ Sum.inr) (unitSource above X'.web x))
            (e'.symm_apply_apply (.inl c)).symm
        · funext y
          obtain ⟨x, rfl⟩ := e'.surjective y
          change _ = (τ ∘ e' ∘ Sum.inr) (unitSource above X'.web (e'.symm (e' x)))
          rw [e'.symm_apply_apply]
          rcases x with c | x
          · exact (hc c).symm.trans (hb c)
          · rfl
    · intro ρ _ hρ
      have hn : ¬ (X'.web.Adm ρ ∧ τ = ρ ∘ unitSource above X'.web ∘ e'.symm) := fun h => hρ (by
        funext x
        rw [h.2]
        exact congrArg (fun y => ρ (unitSource above X'.web y)) (e'.symm_apply_apply (.inr x)).symm)
      rw [ht', Web.chi_neg hn, mul_zero]
    · simp
  have hr : (t ≫ g).val σ τ =
      Web.chi (X.web.Adm σ) * g.val (σ ∘ unitSource above X.web ∘ e.symm) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply,
      Finset.sum_eq_single (σ ∘ unitSource above X.web ∘ e.symm), ht]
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
private theorem strands_proj (σ τ : Fin 3 → Bool) :
    ((strands (P := P) (k := k)).web.proj σ τ : R) = Web.chi (∀ c, σ c = τ c) := by
  by_cases h : σ = τ
  · subst h
    have h : (strands (P := P) (k := k)).web.Adm σ := fun p hp => (hp ⟨p, rfl⟩).elim
    rw [Web.proj_apply_self, Web.chi_pos h, Web.chi_pos fun _ => rfl]
  · rw [Web.proj_apply_ne _ h, Web.chi_neg fun hc => h (funext hc)]

private theorem strands_id : ((𝟙 (Diagram.flat (strands (P := P) (k := k))).complex.X :
    (Diagram.flat strands).complex.X ⟶ (Diagram.flat strands).complex.X) () ()).val =
      (strands (P := P) (k := k)).web.proj := by
  erw [Mat_.id_apply_self]
  rfl

private theorem strands_sgn : ((Diagram.flat (strands (P := P) (k := k))).complex.sgn () ()).val =
    (strands (P := P) (k := k)).web.proj := by
  have h : (Diagram.flat (strands (P := P) (k := k))).complex.deg () = 0 := rfl
  simp only [Cx.sgn, h, Int.negOnePow_zero, one_smul]
  exact strands_id

/-- Inserting strands above a resolution commutes with every signed edge (F l.1272–1283). -/
theorem above_edge (D : Diagram P k (Fin 3)) (i j : D.complex.X.ι) :
    D.complex.d i j ≫ (aboveTerm (D.complex.X.X j)).iso.hom =
      (aboveTerm (D.complex.X.X i)).iso.hom ≫
        (stack (.flat strands) D).complex.d ((), i) ((), j) := by
  refine unit_comm true (Y := stackObject strands (D.complex.X.X i))
    (Y' := stackObject strands (D.complex.X.X j)) (Equiv.refl _) (Equiv.refl _) _ _ _ _
    (aboveTerm_val _) (aboveTerm_val _) fun σ τ h => ?_
  have ha : (stackWeb strandsWeb (D.complex.X.X i).web).Adm
      (σ ∘ unitSource true (D.complex.X.X i).web) := by
    rw [← cutThree_above, Web.relabel_adm]
    exact cutThree_adm true _ h
  refine (Movie.MM6.stack_d_entry (.flat strands) D ((), i) ((), j) _ _ ha).trans ?_
  unfold Movie.MM6.entry
  dsimp only
  rw [strands_sgn, strands_proj]
  refine (congrArg (· + _) (zero_mul _)).trans ((zero_add _).trans ?_)
  rfl

/-- Inserting strands below a resolution commutes with every signed edge (F l.1272–1283). -/
theorem below_edge (D : Diagram P k (Fin 3)) (i j : D.complex.X.ι) :
    D.complex.d i j ≫ (belowTerm (D.complex.X.X j)).iso.hom =
      (belowTerm (D.complex.X.X i)).iso.hom ≫
        (stack D (.flat strands)).complex.d (i, ()) (j, ()) := by
  refine unit_comm false (Y := stackObject (D.complex.X.X i) strands)
    (Y' := stackObject (D.complex.X.X j) strands) (sumComm _ _) (sumComm _ _) _ _ _ _
    (belowTerm_val _) (belowTerm_val _) fun σ τ h => ?_
  have ha : (stackWeb (D.complex.X.X i).web strandsWeb).Adm
      (σ ∘ unitSource false (D.complex.X.X i).web ∘ (sumComm (Fin 3) _).symm) := by
    rw [← cutThree_below, Web.relabel_adm]
    have hc := cutThree_adm false _ h
    rw [← belowLabels_comp] at hc
    exact hc
  refine (Movie.MM6.stack_d_entry D (.flat strands) (i, ()) (j, ()) _ _ ha).trans ?_
  unfold Movie.MM6.entry
  dsimp only
  rw [strands_id, strands_proj]
  refine (congrArg (_ + ·) (mul_zero _)).trans ((add_zero _).trans ((mul_comm _ _).trans ?_))
  rfl

/-- Parallel strands above a diagram are a unit for stacking. -/
def stackAbove (D : Diagram P k (Fin 3)) :
    CubeRecut D.complex (stack (.flat strands) D).complex where
  vertex := (Equiv.punitProd D.complex.X.ι).symm
  term i := aboveTerm (D.complex.X.X i)
  degree i := zero_add (D.complex.deg i)
  edge := above_edge D

/-- Parallel strands below a diagram are a unit for stacking. -/
def stackBelow (D : Diagram P k (Fin 3)) :
    CubeRecut D.complex (stack D (.flat strands)).complex where
  vertex := (Equiv.prodPUnit D.complex.X.ι).symm
  term i := belowTerm (D.complex.X.X i)
  degree i := add_zero (D.complex.deg i)
  edge := below_edge D

end ExoticS4.Gl2.Tangle.ReidemeisterThree
