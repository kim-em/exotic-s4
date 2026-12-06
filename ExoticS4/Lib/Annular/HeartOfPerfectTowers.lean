module

public import ExoticS4.Lib.Annular.FiniteFiltration
public import ExoticS4.Lib.Annular.LabelGeneration
public import ExoticS4.Lib.Annular.SortLabelTowers

/-!
# Finite length on the perfect envelope

Take perverse cohomology of a tower sorted at the two cuts around zero.
The degree-zero cells give a filtration, and a heart retract of the whole
perfect tower receives an epimorphism from that filtered object. The
argument does not use the augmented fiber (X 4214–4222).
-/

public section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open scoped ZeroObject

variable {H ι : Type*} [Category* H] [Abelian H] {L : ι → H}

/-- Transport a finite label filtration along an isomorphism of heart objects. -/
theorem LabelFiltration.of_iso {X Y : H} (h : LabelFiltration L X) (e : X ≅ Y) :
    LabelFiltration L Y := by
  cases h with
  | zero hz => exact .zero (hz.of_iso e.symm)
  | step a i p w he tail =>
    refine .step a (i ≫ e.hom) (e.inv ≫ p) (by simp [w]) ?_ tail
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.mk i p w)
      (Iso.refl _) e (Iso.refl _) (by simp) (by simp)) he

private theorem one_label {X : H} {a : ι} (u : L a ≅ X) : LabelFiltration L X :=
  .step a u.hom (cokernel.π u.hom) (cokernel.condition _)
    { exact := ShortComplex.exact_cokernel _ } (.zero (isZero_cokernel_of_epi _))

private theorem prepend_label {s : ShortComplex H} (he : s.ShortExact)
    (h : IsZero s.X₁ ∨ ∃ a, Nonempty (L a ≅ s.X₁)) (tail : LabelFiltration L s.X₃) :
    LabelFiltration L s.X₂ := by
  rcases h with hz | ⟨a, ⟨u⟩⟩
  · have := he.isIso_g_iff.2 hz
    exact tail.of_iso (asIso s.g).symm
  · refine .step a (u.hom ≫ s.f) s.g (by simp) ?_ tail
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk u.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp)) he

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (F : C ⥤ H) [F.IsHomological]

private theorem vanishes_on_tower {P : ObjectProperty C} {n : ℤ}
    (vanish : ∀ ⦃A⦄, P A → IsZero (F.obj (A⟦n⟧))) {A : C} {m : ℕ}
    (h : P.extensionProductIter m A) : IsZero (F.obj (A⟦n⟧)) := by
  induction m generalizing A with
  | zero => exact vanish h
  | succ m ih =>
    rw [extensionProductIter_succ] at h
    obtain ⟨B, D, i, p, e, ht, hB, hD⟩ := h
    exact (F.map_distinguished_exact _ (Triangle.shift_distinguished _ ht n)).isZero_of_both_isZero
      (vanish hB) (ih hD)

private theorem zero_on_tower {P : ObjectProperty C}
    (vanish : ∀ ⦃A⦄, P A → IsZero (F.obj A)) {A : C} {m : ℕ}
    (h : P.extensionProductIter m A) : IsZero (F.obj A) :=
  (vanishes_on_tower F (n := 0) (fun X hX =>
    (vanish hX).of_iso (F.mapIso ((shiftFunctorZero C ℤ).app X))) h).of_iso
      (F.mapIso ((shiftFunctorZero C ℤ).app A)).symm

private theorem labels_on_tower {P : ObjectProperty C}
    (concentrated : ∀ ⦃A⦄, P A → FiberInDegreeZero F A)
    (labels : ∀ ⦃A⦄, P A → IsZero (F.obj A) ∨ ∃ a, Nonempty (L a ≅ F.obj A))
    {A : C} {m : ℕ} (h : P.extensionProductIter m A) : LabelFiltration L (F.obj A) := by
  induction m generalizing A with
  | zero => exact (labels h).elim LabelFiltration.zero fun ⟨_, ⟨u⟩⟩ => one_label u
  | succ m ih =>
    rw [extensionProductIter_succ] at h
    obtain ⟨B, D, i, p, e, ht, hB, hD⟩ := h
    exact prepend_label (fiber_shortExact F ht (concentrated hB)
      (fiberInDegreeZero_tower F concentrated hD)) (labels hB) (ih hD)

variable [IsTriangulated C] {P Z R : ObjectProperty C}
  [P.ContainsZero] [Z.ContainsZero] [R.ContainsZero]

/-- `P,Z,R` are the negative, zero, and positive cohomological shifts of the
internally shifted labels (with zero allowed in each). For the two cuts one
only needs the zero-or-isomorphism test on inverted pairs. A finite perfect
presentation of each heart object may end in an arbitrary retract. -/
theorem filteredCovers_of_perfectTowers
    (low : ∀ ⦃A⦄, P A → IsZero (F.obj A))
    (high : ∀ ⦃A⦄, R A → IsZero (F.obj A))
    (highNext : ∀ ⦃A⦄, R A → IsZero (F.obj (A⟦(1 : ℤ)⟧)))
    (middle : ∀ ⦃A⦄, Z A → FiberInDegreeZero F A)
    (labels : ∀ ⦃A⦄, Z A → IsZero (F.obj A) ∨ ∃ a, Nonempty (L a ≅ F.obj A))
    (first : ∀ ⦃A B⦄, (P ⊔ Z) A → R B → ∀ e : B ⟶ A⟦(1 : ℤ)⟧, e = 0 ∨ IsIso e)
    (second : ∀ ⦃A B⦄, P A → Z B → ∀ e : B ⟶ A⟦(1 : ℤ)⟧, e = 0 ∨ IsIso e)
    (perfect : ∀ X : H, ∃ (Y : C) (n : ℕ),
      ((P ⊔ Z) ⊔ R).extensionProductIter n Y ∧ Nonempty (Retract X (F.obj Y))) :
    HasFilteredCovers L := by
  intro X
  obtain ⟨W, hW, hw⟩ := P.exists_prop_of_containsZero
  let : (P ⊔ Z).ContainsZero := ⟨⟨W, hW, Or.inl hw⟩⟩
  obtain ⟨Y, n, hY, ⟨r⟩⟩ := perfect X
  obtain ⟨A, B, i, p, e, ht, hA, hB⟩ := sort_tower_at_cut (exchange_cells first) n Y hY
  obtain ⟨U, V, j, q, d, hs, hU, hV⟩ := sort_tower_at_cut (exchange_cells second) n B hB
  have monoP : Mono (F.map p) := (F.map_distinguished_exact _ ht).mono_g
    ((zero_on_tower F high hA).eq_of_src _ _)
  have epiP : Epi (F.map p) := (F.map_distinguished_exact _ (rot_of_distTriang _ ht)).epi_f
    ((vanishes_on_tower F highNext hA).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (F.map p)
  have epiJ : Epi (F.map j) := (F.map_distinguished_exact _ hs).epi_f
    ((zero_on_tower F low hV).eq_of_tgt _ _)
  exact ⟨F.obj U, labels_on_tower F middle labels hU, F.map j ≫ inv (F.map p) ≫ r.r,
    inferInstance⟩

section Perverse

variable (S : ι → C)
  (concentrated : ∀ a (n : ℤ), n ≠ 0 → IsZero (F.obj ((S a)⟦n⟧)))
  (realizes : ∀ a, L a ≅ F.obj (S a))
  (negative : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)
  (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)

include concentrated realizes negative schur in
/-- Given perverse cohomology, perfect generation by shifts and the Hom
bounds imply filtered covers on the entire heart. The final retract may
alternatively be supplied before applying perverse cohomology. -/
theorem filteredCovers_of_shiftedLabels
    (perfect : ∀ X : H, ∃ (Y : C) (n : ℕ),
      (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X (F.obj Y))) :
    HasFilteredCovers L := by
  let P := ShiftCell S (· < 0)
  let Z := ShiftCell S (· = 0)
  let R := ShiftCell S (0 < ·)
  have atZero {p : ℤ → Prop} (hn : ∀ t, p t → t ≠ 0) {A} (h : ShiftCell S p A) :
      IsZero (F.obj A) :=
    h.elim (F.map_isZero ·) fun ⟨a, t, ht, e⟩ => e ▸ concentrated a t (hn t ht)
  apply filteredCovers_of_perfectTowers (P := P) (Z := Z) (R := R) F
    (fun {_} hx => atZero (fun _ h => ne_of_lt h) hx)
    (fun {_} hx => atZero (fun _ h => ne_of_gt h) hx)
  · rintro A (hz | ⟨a, t, ht, rfl⟩)
    · exact F.map_isZero ((shiftFunctor C (1 : ℤ)).map_isZero hz)
    · exact (concentrated a (t + 1) (by change 0 < t at ht; omega)).of_iso
        (F.mapIso ((shiftFunctorAdd C t 1).app (S a)).symm)
  · rintro A (hz | ⟨a, t, ht, rfl⟩) n hn
    · exact F.map_isZero ((shiftFunctor C n).map_isZero hz)
    · subst t
      exact (concentrated a n hn).of_iso
        (F.mapIso ((shiftFunctor C n).mapIso ((shiftFunctorZero C ℤ).app (S a))))
  · rintro A (hz | ⟨a, t, ht, rfl⟩)
    · exact Or.inl (F.map_isZero hz)
    · subst t
      exact Or.inr ⟨a, ⟨realizes a ≪≫ (F.mapIso ((shiftFunctorZero C ℤ).app (S a))).symm⟩⟩
  · rintro A B (h | h) hb e
    · exact shiftCell_crossing negative schur (p := (· < 0)) (q := (0 < ·))
        (fun _ _ => lt_trans) h hb e
    · exact shiftCell_crossing negative schur (p := (· = 0)) (q := (0 < ·))
        (fun _ _ e h => e ▸ h) h hb e
  · intro A B ha hb e
    exact shiftCell_crossing negative schur (p := (· < 0)) (q := (· = 0))
      (fun _ _ h e => e ▸ h) ha hb e
  · intro X
    obtain ⟨Y, n, hY, r⟩ := perfect X
    have incl : ShiftCell S (fun _ => True) ≤ (P ⊔ Z) ⊔ R := by
      rintro _ (hz | ⟨a, t, _, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl hz))
      · rcases lt_trichotomy t 0 with h | h | h
        · exact Or.inl (Or.inl (Or.inr ⟨a, t, h, rfl⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨a, t, h, rfl⟩))
        · exact Or.inr (Or.inr ⟨a, t, h, rfl⟩)
    exact ⟨Y, n, monotone_extensionProductIter incl n Y hY, r⟩

end Perverse

end ExoticS4.Annular
