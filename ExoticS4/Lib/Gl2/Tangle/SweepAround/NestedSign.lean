/- The sign of nested RII moves (MWW Lemma 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalScalar
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TransposeSign

/-!
# The sign of nested RII moves

Cancelling an inner pair of diagrams and then the outer pair multiplies the signs of the two
cancellations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- A change of cuts preserves every label of the resolutions. -/
theorem preserves_recut {S : Type*} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L)
    {s : K.X.ι → S} {t : L.X.ι → S} (h : ∀ i, s i = t (r.vertex i)) : Preserves s t r.matrix := by
  intro i j hij
  by_cases e : r.vertex i = j
  · exact (h i).trans (congrArg t e)
  · exact (hij (by simp [CubeRecut.matrix, e])).elim

/-- The inverse of a change of cuts preserves every label of the resolutions. -/
theorem preserves_recut_inverse {S : Type*} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L)
    {s : K.X.ι → S} {t : L.X.ι → S} (h : ∀ i, s i = t (r.vertex i)) :
    Preserves t s r.inverse := by
  intro j i hij
  by_cases e : j = r.vertex i
  · exact (congrArg t e).trans (h i).symm
  · exact (hij (by simp [CubeRecut.inverse, e])).elim

/-- Transposing the inverse of a change of cuts gives the change of cuts. -/
theorem TransposeSign.recut_inverse {K L : Cx (FoamCat P k C)} (r : CubeRecut K L) :
    TransposeSign r.inverse r.matrix (fun _ => 1) := fun i j σ τ =>
  ((one_mul _).trans ((TransposeSign.recut r j i τ σ).trans (one_mul _))).symm

/-- A local map preserving a label preserves it in every exterior. -/
theorem preserves_localState {S : Type*} {X Y : Diagram P k C} {φ : X.complex ⟶ Y.complex}
    {s : X.complex.X.ι → S} {t : Y.complex.X.ι → S} (h : Preserves s t φ.f) : {D : Type} →
    (H : DiagramContext P k C D) →
    Preserves (fun i => s (H.localState X i)) (fun i => t (H.localState Y i)) (H.map φ).f
  | _, .hole => h
  | _, .left H _ => (Preserves.tensor FoamCat.tensor (preserves_localState h H)
      (Preserves.id id)).postcomp Prod.fst
  | _, .right _ H => (Preserves.tensor FoamCat.tensor (Preserves.id id)
      (preserves_localState h H)).postcomp Prod.snd
  | _, .reglue θ H => Preserves.map (FoamCat.reglue θ) (preserves_localState h H)
  | _, .close f H => Preserves.map (FoamCat.reindex f) (preserves_localState h H)

section Cancel
open Vertical
variable (s : C → Bool) [Fintype C] [DecidableEq C] {D E D' E' : Diagram P k C}

/-- Parallel strands as a diagram. -/
abbrev strandsDiagram : Diagram P k C := .flat (strands (P := P) (k := k) (C := C))

/-- Cancel the lower two of three stacked diagrams. -/
private def inner (D : Diagram P k C)
    (v : Cx.HEquiv (stack s D' E').complex (strandsDiagram (P := P) (k := k)).complex) :
    Cx.HEquiv (stack s (stack s D D') E').complex D.complex :=
  ((Cx.HEquiv.ofIso (assoc s D D' E').iso).trans
    ((below s D).mapHEquiv (X := stack s D' E') (Y := strandsDiagram) v)).trans
      (Cx.HEquiv.ofIso (unitBelow s D).iso.symm)

private theorem inner_sign
    {v : Cx.HEquiv (stack s D' E').complex (strandsDiagram (P := P) (k := k)).complex}
    {t : D'.complex.X.ι × E'.complex.X.ι → R} (hv : TransposeSign v.hom.f v.inv.f t) :
    TransposeSign (inner s D v).hom.f (inner s D v).inv.f
      (fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι => t (i.1.2, i.2)) := by
  have h₁ := TransposeSign.recut (assoc s D D' E')
  have h₂ := hv.map (below s D)
  have h₃ := TransposeSign.recut_inverse (unitBelow s D)
  have h₄ := h₁.comp h₂ (t := fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι =>
    t (i.1.2, i.2)) (preserves_recut _ fun _ => rfl)
  have h₅ := h₄.comp h₃ (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (h₅ i j σ τ).trans (congrArg (· * _) ((mul_one _).trans (one_mul _)))

private theorem inner_preserves
    (v : Cx.HEquiv (stack s D' E').complex (strandsDiagram (P := P) (k := k)).complex) :
    Preserves (fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι => i.1.1)
      (fun j : D.complex.X.ι => j) (inner s D v).hom.f := by
  have h₁ : Preserves (fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι => i.1.1)
      (fun j : D.complex.X.ι × D'.complex.X.ι × E'.complex.X.ι => j.1) (assoc s D D' E').matrix :=
    preserves_recut _ fun _ => rfl
  have h₂ : Preserves (fun i : D.complex.X.ι × D'.complex.X.ι × E'.complex.X.ι => i.1)
      (fun j : D.complex.X.ι × Unit => j.1)
      ((below s D).map (X := stack s D' E') (Y := strandsDiagram) v.hom).f :=
    ((below s D).map_preserves_spectator (X := stack s D' E') (Y := strandsDiagram) v.hom).postcomp
      Prod.fst
  have h₃ : Preserves (fun i : D.complex.X.ι × Unit => i.1) (fun j : D.complex.X.ι => j)
      (unitBelow s D).inverse :=
    preserves_recut_inverse _ fun _ => rfl
  exact (h₁.comp h₂).comp h₃

/-- **MWW Lemma 3.11** (lines 586–601), nested moves. Cancelling an inner pair of diagrams and then
the outer pair multiplies the signs of the two cancellations. -/
theorem TransposeSign.cancel
    {u : Cx.HEquiv (stack s D E).complex (strandsDiagram (P := P) (k := k)).complex}
    {v : Cx.HEquiv (stack s D' E').complex (strandsDiagram (P := P) (k := k)).complex}
    {a : D.complex.X.ι × E.complex.X.ι → R} {b : D'.complex.X.ι × E'.complex.X.ι → R}
    (hu : TransposeSign u.hom.f u.inv.f a) (hv : TransposeSign v.hom.f v.inv.f b) :
    TransposeSign (StackInverse.cancel s u v).hom.f (StackInverse.cancel s u v).inv.f
      (fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι × E.complex.X.ι =>
        b (i.1.2, i.2.1) * a (i.1.1, i.2.2)) := by
  have h₁ := TransposeSign.recut_inverse (assoc s (stack s D D') E' E)
  have h₂ := (inner_sign (D := D) s hv).map (above s E)
  have p₁ := preserves_localState (inner_preserves (D := D) s v) (above s E)
  have p₂ := (above s E).map_preserves_spectator (inner s D v).hom
  have p : Preserves (fun i : ((D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι) ×
      E.complex.X.ι => a (i.1.1.1, i.2)) a ((above s E).map (inner s D v).hom).f :=
    fun i j h => by
      have e₁ : i.1.1.1 = j.1 := p₁ i j h
      have e₂ : ((), i.2) = ((), j.2) := p₂ i j h
      have e₃ : i.2 = j.2 := (Prod.mk.inj e₂).2
      exact congrArg a (Prod.ext e₁ e₃)
  have h₃ := h₂.comp hu p
  have h₄ := h₁.comp h₃ (t := fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι ×
    E.complex.X.ι => b (i.1.2, i.2.1) * a (i.1.1, i.2.2)) (preserves_recut_inverse _ fun _ => rfl)
  intro i j σ τ
  exact (h₄ i j σ τ).trans (congrArg (· * _) (one_mul _))

/-- If the two cancellations are supported on the resolutions with `a` and `b`, then the nested
cancellation is supported on the resolutions with both (MWW Lemma 3.10, lines 579–585). -/
theorem preserves_cancel
    {u : Cx.HEquiv (stack s D E).complex (strandsDiagram (P := P) (k := k)).complex}
    {v : Cx.HEquiv (stack s D' E').complex (strandsDiagram (P := P) (k := k)).complex}
    {a : D.complex.X.ι × E.complex.X.ι → Prop} {b : D'.complex.X.ι × E'.complex.X.ι → Prop}
    (hu : Preserves a (fun _ => True) u.hom.f) (hv : Preserves b (fun _ => True) v.hom.f) :
    Preserves (fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι × E.complex.X.ι =>
      b (i.1.2, i.2.1) ∧ a (i.1.1, i.2.2)) (fun _ => True) (StackInverse.cancel s u v).hom.f := by
  have h₁ : Preserves (fun i : (D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι =>
      b (i.1.2, i.2)) (fun _ => True) (inner s D v).hom.f :=
    ((preserves_recut (assoc s D D' E')
      (t := fun i : D.complex.X.ι × D'.complex.X.ι × E'.complex.X.ι => b i.2) fun _ => rfl).comp
        (preserves_localState hv (below s D))).comp
          (preserves_recut_inverse (unitBelow s D) (s := fun _ => True) fun _ => rfl)
  have p₀ := preserves_localState h₁ (above s E)
  have p₁ := preserves_localState (inner_preserves (D := D) s v) (above s E)
  have p₂ := (above s E).map_preserves_spectator (inner s D v).hom
  have p : Preserves (fun i : ((D.complex.X.ι × D'.complex.X.ι) × E'.complex.X.ι) ×
      E.complex.X.ι => b (i.1.1.2, i.1.2) ∧ a (i.1.1.1, i.2)) a
        ((above s E).map (inner s D v).hom).f := fun i j h => by
    have e₀ : b (i.1.1.2, i.1.2) = True := p₀ i j h
    have e₁ : i.1.1.1 = j.1 := p₁ i j h
    have e₂ : ((), i.2) = ((), j.2) := p₂ i j h
    have e₃ : i.2 = j.2 := (Prod.mk.inj e₂).2
    exact (congrArg (· ∧ _) e₀).trans ((true_and _).trans (congrArg a (Prod.ext e₁ e₃)))
  exact (preserves_recut_inverse (assoc s (stack s D D') E' E) fun _ => rfl).comp (p.comp hu)

end Cancel

end ExoticS4.Gl2.Tangle.SweepAround
