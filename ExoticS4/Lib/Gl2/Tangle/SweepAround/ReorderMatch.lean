/- Reorderings of matched diagrams have the same entries. -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Beside

/-!
# Reorderings of matched diagrams

Two reorderings of matched diagrams with matched common subdivisions and the same signs have the
same entries. This compares the front and back diagrams of the sweep across a change of cuts which
subdivides arcs.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool Equiv Diagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

private theorem units_smul_val' {X Y : FoamCat P k C} (u : ℤˣ) (f : X ⟶ Y) (σ : X.E → Bool)
    (τ : Y.E → Bool) : (u • f).val σ τ = ((u : ℤ) : R) * f.val σ τ := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def]

variable {D D' E E' : Diagram P k C} (ρ : D.Reordering E) (ρ' : D'.Reordering E')
  (m : D.Match D') (l : E.Match E')

/-- The entry of a reordering at corresponding resolutions. -/
theorem Reordering.matrix_val_of_vertex {a : D.complex.X.ι} {b : E.complex.X.ι}
    (hb : ρ.vertex a = b) (σ : (D.complex.X.X a).E → Bool) (τ : (E.complex.X.X b).E → Bool)
    (hτ : (E.complex.X.X b).web.Adm τ) :
    (ρ.recut.matrix a b).val σ τ = Web.chi ((D.complex.X.X a).web.Adm σ ∧
      (σ ∘ (D.arcs a).symm) ∘ (ρ.left.source ∘ ρ.arc.symm) =
        (τ ∘ (E.arcs b).symm) ∘ ρ.right.source) := by
  subst hb
  exact (congrArg (fun f => f.val σ τ) (ρ.recut.matrix_vertex a)).trans (ρ.term_val a σ τ hτ)

/-- The entries of a reordering vanish away from corresponding resolutions. -/
theorem Reordering.matrix_of_ne {a : D.complex.X.ι} {b : E.complex.X.ι} (hb : ¬ ρ.vertex a = b) :
    ρ.recut.matrix a b = 0 := by
  unfold CubeRecut.matrix
  split
  · exact absurd ‹_› hb
  · rfl

/-- Reorderings of matched diagrams have the same entries, if the common subdivisions are matched
compatibly with the matches of the resolutions and the signs agree. -/
theorem Reordering.entry_match (hv : ∀ i, ρ'.vertex (m.index i) = l.index (ρ.vertex i))
    (hs : ∀ j, ρ'.sign (l.index j) = ρ.sign j) (ν : ρ.right.obj.E ≃ ρ'.right.obj.E)
    (hL : ∀ i x, (D'.arcs (m.index i)).symm (ρ'.left.source (ρ'.arc.symm (ν x))) =
      (m.web i).arc ((D.arcs i).symm (ρ.left.source (ρ.arc.symm x))))
    (hR : ∀ j x, (E'.arcs (l.index j)).symm (ρ'.right.source (ν x)) =
      (l.web j).arc ((E.arcs j).symm (ρ.right.source x))) :
    ∀ (i : D.complex.X.ι) (j : E.complex.X.ι) (σ : (D.complex.X.X i).E → Bool)
      (τ : (E.complex.X.X j).E → Bool),
      (ρ'.iso.hom.f (m.index i) (l.index j)).val (σ ∘ (m.web i).arc.symm)
        (τ ∘ (l.web j).arc.symm) = (ρ.iso.hom.f i j).val σ τ := by
  intro i j σ τ
  have h₁ : ρ.iso.hom.f i j = ρ.sign j • ρ.recut.matrix i j :=
    Cx.comp_signs (X := D.complex.X) (Y := E.complex.X) ρ.sign ρ.recut.matrix i j
  have h₂ : ρ'.iso.hom.f (m.index i) (l.index j) =
      ρ'.sign (l.index j) • ρ'.recut.matrix (m.index i) (l.index j) :=
    Cx.comp_signs (X := D'.complex.X) (Y := E'.complex.X) ρ'.sign ρ'.recut.matrix _ _
  rw [h₁, h₂]
  erw [units_smul_val', units_smul_val']
  rw [hs]
  congr 1
  by_cases e : ρ.vertex i = j
  · by_cases hτ : (E.complex.X.X j).web.Adm τ
    · have hτ' : (E'.complex.X.X (l.index j)).web.Adm (τ ∘ (l.web j).arc.symm) := by
        refine ((l.web j).adm _).mp ?_
        convert hτ using 2
        exact funext fun x => congrArg τ ((l.web j).arc.symm_apply_apply x)
      rw [Reordering.matrix_val_of_vertex ρ e σ τ hτ,
        Reordering.matrix_val_of_vertex ρ' ((hv i).trans (congrArg _ e)) _ _ hτ']
      refine Web.chi_congr (and_congr ?_ ?_)
      · have hs' : (σ ∘ (m.web i).arc.symm) ∘ (m.web i).arc = σ :=
          funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
        exact ((m.web i).adm _).symm.trans (Eq.to_iff (congrArg _ hs'))
      · rw [funext_iff, funext_iff, ← ν.forall_congr_right]
        refine forall_congr' fun x => ?_
        simp only [Function.comp_apply, hL, hR, Equiv.symm_apply_apply]
    · have ht : (τ ∘ (l.web j).arc.symm) ∘ (l.web j).arc = τ :=
        funext fun x => congrArg τ ((l.web j).arc.symm_apply_apply x)
      have z : (ρ.recut.matrix i j).val σ τ = 0 := by
        by_contra h
        exact hτ (((ρ.recut.matrix i j).property.supported _ _ h).2.1)
      have z' : (ρ'.recut.matrix (m.index i) (l.index j)).val (σ ∘ (m.web i).arc.symm)
          (τ ∘ (l.web j).arc.symm) = 0 := by
        by_contra h
        have a := ((l.web j).adm _).mpr
          (((ρ'.recut.matrix (m.index i) (l.index j)).property.supported _ _ h).2.1)
        exact hτ (ht ▸ a)
      exact z'.trans z.symm
  · rw [Reordering.matrix_of_ne ρ e, Reordering.matrix_of_ne ρ' fun a =>
      e (l.index.injective ((hv i).symm.trans a))]
    rfl

/-- Reorderings of matched diagrams have the same entries, if the common subdivisions are matched
compatibly with the matches of the resolutions and the signs agree. -/
theorem Reordering.sameEntries (hv : ∀ i, ρ'.vertex (m.index i) = l.index (ρ.vertex i))
    (hs : ∀ j, ρ'.sign (l.index j) = ρ.sign j) (ν : ρ.right.obj.E ≃ ρ'.right.obj.E)
    (hL : ∀ i x, (D'.arcs (m.index i)).symm (ρ'.left.source (ρ'.arc.symm (ν x))) =
      (m.web i).arc ((D.arcs i).symm (ρ.left.source (ρ.arc.symm x))))
    (hR : ∀ j x, (E'.arcs (l.index j)).symm (ρ'.right.source (ν x)) =
      (l.web j).arc ((E.arcs j).symm (ρ.right.source x))) :
    SameEntries m l ρ.iso.hom.f ρ'.iso.hom.f :=
  funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ =>
    Reordering.entry_match ρ ρ' m l hv hs ν hL hR i j σ τ)

end ExoticS4.Gl2.Tangle.SweepAround
