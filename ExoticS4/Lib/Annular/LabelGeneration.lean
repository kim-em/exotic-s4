module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Finite label filtrations from filtered covers

In an abelian heart it suffices for each object to be a quotient of one
finite tower of the proposed labels. The scalar Hom test then gives
simplicity; taking images of the filtration gives a tower on the object
itself. In particular no chosen splitting needs to preserve a tower
(X 4214–4222).
-/

public section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits

variable {H ι : Type*} [Category* H] [Abelian H] (L : ι → H)

/-- A finite filtration starting with a label subobject, including the empty
filtration on any zero object (X 4202–4204). -/
inductive LabelFiltration : H → Prop
  | zero {X} (h : IsZero X) : LabelFiltration X
  | step {X Q} (a : ι) (i : L a ⟶ X) (p : X ⟶ Q) (w : i ≫ p = 0)
      (exact : (ShortComplex.mk i p w).ShortExact) (tail : LabelFiltration Q) :
      LabelFiltration X

/-- A geometric cover condition weaker than choosing a filtration on the
object: only the domain of the epimorphism is filtered (X 4219–4220). -/
@[expose] def HasFilteredCovers : Prop :=
  ∀ X : H, ∃ Y, LabelFiltration L Y ∧ ∃ f : Y ⟶ X, Epi f

variable {L}

private theorem zero_from_tower {X Y : H} (h : LabelFiltration L Y)
    (hz : ∀ a (g : L a ⟶ X), g = 0) (f : Y ⟶ X) : f = 0 := by
  induction h with
  | zero h => exact h.eq_of_src _ _
  | step a i p w e _ ih =>
    have := e.epi_g
    obtain ⟨t, ht⟩ := e.exact.desc' f (hz a (i ≫ f))
    simpa only [ih t, comp_zero] using ht.symm

/-- Every nonzero object with a filtered cover receives a nonzero label arrow. -/
theorem label_maps_to_nonzero (cover : HasFilteredCovers L) {X : H} (hx : ¬IsZero X) :
    ∃ a, ∃ f : L a ⟶ X, f ≠ 0 := by
  by_contra! hz
  obtain ⟨Y, hY, p, hp⟩ := cover X
  exact hx ((IsZero.iff_id_eq_zero X).2 ((cancel_epi p).1
    (by simp [zero_from_tower hY hz p])))

variable (cover : HasFilteredCovers L)
  (nonzero : ∀ a, ¬IsZero (L a))
  (schur : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f)

include cover nonzero schur in
/-- Schur orthogonality and filtered covers imply that every proposed label
is simple in this very heart (X 4214–4220). -/
theorem simple_label_of_covers (a : ι) : Simple (L a) where
  mono_isIso_iff_nonzero {Y} i _ := ⟨fun hi hi0 => nonzero a
    ((IsZero.iff_id_eq_zero _).2 ((IsIso.inv_hom_id i).symm.trans
      ((inv i ≫= hi0).trans comp_zero))),
    fun hi => by
      obtain ⟨b, g, hg⟩ := label_maps_to_nonzero cover
        (fun hY : IsZero Y => hi (hY.eq_of_src _ _))
      have := schur b a (g ≫ i) (fun h => hg ((cancel_mono i).1 (h.trans zero_comp.symm)))
      have : Epi i := epi_of_epi_fac (rfl : g ≫ i = g ≫ i)
      exact isIso_of_mono_of_epi i⟩

include cover nonzero schur in
/-- Every simple of the heart is one of the labels (X 4202–4204). -/
theorem simple_covered_of_covers (X : H) [Simple X] : ∃ a, Nonempty (X ≅ L a) := by
  obtain ⟨a, f, hf⟩ := label_maps_to_nonzero cover (Simple.not_isZero X)
  have := simple_label_of_covers cover nonzero schur a
  have := mono_of_ne_zero_from_simple hf
  have := isIso_of_mono_of_ne_zero hf
  exact ⟨a, ⟨(asIso f).symm⟩⟩

/-- Taking images of the stages gives a finite filtration of any quotient
when the labels are simple, even when the epimorphism splits no stages. -/
theorem LabelFiltration.of_epi (simple : ∀ a, Simple (L a)) {Y X : H}
    (h : LabelFiltration L Y) (f : Y ⟶ X) [Epi f] : LabelFiltration L X := by
  induction h generalizing X with
  | zero h => exact .zero ((IsZero.iff_id_eq_zero X).2
      ((cancel_epi f).1 (h.eq_of_src _ _)))
  | step a i p w e _ ih =>
    have := e.epi_g
    by_cases hi : i ≫ f = 0
    · obtain ⟨g, hg⟩ := e.exact.desc' f hi
      have := epi_of_epi_fac hg
      exact ih g
    · have := simple a
      have := mono_of_ne_zero_from_simple hi
      let q := cokernel.π (i ≫ f)
      have hq : (i ≫ f) ≫ q = 0 := cokernel.condition _
      obtain ⟨g, hg⟩ := e.exact.desc' (f ≫ q) ((Category.assoc _ _ _).symm.trans hq)
      have := epi_of_epi_fac hg
      exact .step a (i ≫ f) q hq { exact := ShortComplex.exact_cokernel _ } (ih g)

include cover nonzero schur in
/-- Finite generation for every object of an abelian heart from filtered covers
and the degree-zero test on labels alone (X 4214–4222). -/
theorem labelFiltration_of_covers (X : H) : LabelFiltration L X :=
  let ⟨_Y, hY, p, _hp⟩ := cover X
  hY.of_epi (simple_label_of_covers cover nonzero schur) p

end ExoticS4.Annular
