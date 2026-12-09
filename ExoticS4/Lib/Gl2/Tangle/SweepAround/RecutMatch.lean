/- Changes of cuts of stacks at matched resolutions. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalUnit
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedComparison

/-!
# Changes of cuts of stacks at matched resolutions

The front and back diagrams of the sweep are matched (MWW lines 446–495). Changes of cuts with
corresponding maps of arcs have the same entries in both. This applies to the reassociation of
stacks and to the insertion of parallel strands.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv MovieTool
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- Changes of cuts with corresponding maps of arcs have the same entries at matched resolutions. -/
theorem Diagram.Match.pullback_recut {D D' E E' : Diagram P k C} (m : D.Match D') (l : E.Match E')
    (r : CubeRecut D.complex E.complex) (r' : CubeRecut D'.complex E'.complex)
    (hv : ∀ i, r'.vertex (m.index i) = l.index (r.vertex i))
    (μ : ∀ i, (E.complex.X.X (r.vertex i)).E → (D.complex.X.X i).E)
    (μ' : ∀ i, (E'.complex.X.X (l.index (r.vertex i))).E → (D'.complex.X.X (m.index i)).E)
    (h : ∀ i, FoamCat.IsPullback (r.term i).iso.hom (μ i))
    (h' : ∀ i, FoamCat.IsPullback (r'.matrix (m.index i) (l.index (r.vertex i))) (μ' i))
    (hμ : ∀ i x, μ' i ((l.web (r.vertex i)).arc x) = (m.web i).arc (μ i x)) :
    m.pullback l r'.matrix = FoamCat.forgetDegree.mapMat_.map r.matrix := by
  have key (i : D.complex.X.ι) (j : E.complex.X.ι) (σ : (D.complex.X.X i).E → Bool)
      (τ : (E.complex.X.X j).E → Bool) : (r'.matrix (m.index i) (l.index j)).val
        (σ ∘ (m.web i).arc.symm) (τ ∘ (l.web j).arc.symm) = (r.matrix i j).val σ τ := by
    by_cases e : r.vertex i = j
    · subst e
      rw [r.matrix_vertex]
      have hs : (σ ∘ (m.web i).arc.symm) ∘ (m.web i).arc = σ :=
        funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
      refine (h' i _ _).trans (Eq.trans (Web.chi_congr (and_congr ?_ ?_)) (h i σ τ).symm)
      · exact ((m.web i).adm _).symm.trans (Eq.to_iff (congrArg _ hs))
      · rw [funext_iff, funext_iff, ← (l.web (r.vertex i)).arc.forall_congr_right]
        refine forall_congr' fun x => ?_
        simp only [Function.comp_apply, hμ, Equiv.symm_apply_apply]
    · have e' : ¬ r'.vertex (m.index i) = l.index j := fun a =>
        e (l.index.injective ((hv i).symm.trans a))
      have z : r.matrix i j = 0 := by simp [CubeRecut.matrix, e]
      have z' : r'.matrix (m.index i) (l.index j) = 0 := by simp [CubeRecut.matrix, e']
      rw [z, z']
      rfl
  exact funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => key i j σ τ)

namespace Vertical
variable (s : C → Bool)

/-- Stacks of matched diagrams are matched. -/
def stackMatch {D D' E E' : Diagram P k C} (m : D.Match D') (l : E.Match E') :
    (stack s D E).Match (stack s D' E') := ((m.tensor l).reglue _).close _

private theorem assoc_isPullback (X Y Z : FoamCat P k C) :
    FoamCat.IsPullback (assocTerm s X Y Z).iso.hom (sumAssoc X.E Y.E Z.E).symm := by
  intro σ τ
  refine (relabel_val (X := object s (object s X Y) Z) (sumAssoc X.E Y.E Z.E)
    (object_assoc s X Y Z) σ τ).trans (Web.chi_congr (and_congr_right fun _ => ?_))
  exact ((sumAssoc X.E Y.E Z.E).eq_comp_symm τ σ).symm

/-- Reassociation of stacks has the same entries at matched resolutions. -/
theorem pullback_assoc {D D' E E' F F' : Diagram P k C} (m : D.Match D') (l : E.Match E')
    (q : F.Match F') :
    (stackMatch s (stackMatch s m l) q).pullback (stackMatch s m (stackMatch s l q))
      (assoc s D' E' F').matrix = FoamCat.forgetDegree.mapMat_.map (assoc s D E F).matrix := by
  refine Diagram.Match.pullback_recut _ _ (assoc s D E F) (assoc s D' E' F') (fun _ => rfl)
    (fun i => (sumAssoc _ _ _).symm) (fun i => (sumAssoc _ _ _).symm)
    (fun i => assoc_isPullback s _ _ _) (fun i => ?_) ?_
  · have e := (assoc s D' E' F').matrix_vertex ((stackMatch s (stackMatch s m l) q).index i)
    exact e ▸ assoc_isPullback s _ _ _
  · rintro i (x | x | x) <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem unitSource_match (outer : C → Bool) {X Y : FoamCat P k C} (m : X.WebMatch Y)
    (x : C ⊕ X.E) : unitSource outer Y.web (x.map id m.arc) =
      m.arc (unitSource outer X.web x) := by
  rcases x with c | x
  · by_cases h : outer c = true <;> simp [unitSource, h, m.out, m.next]
  · rfl

variable [Fintype C] [DecidableEq C]

/-- Inserting strands below has the same entries at matched resolutions. -/
theorem pullback_unitBelow {D D' : Diagram P k C} (m : D.Match D') :
    m.pullback (stackMatch s m (.refl (.flat strands))) (unitBelow s D').matrix =
      FoamCat.forgetDegree.mapMat_.map (unitBelow s D).matrix := by
  refine Diagram.Match.pullback_recut _ _ (unitBelow s D) (unitBelow s D') (fun _ => rfl)
    (fun i => unitSource (fun c => !s c) (D.complex.X.X i).web ∘ (sumComm C _).symm)
    (fun i => unitSource (fun c => !s c) (D'.complex.X.X (m.index i)).web ∘ (sumComm C _).symm)
    (fun i => (exists_below s _).choose_spec.1) (fun i => ?_) ?_
  · have e := (unitBelow s D').matrix_vertex (m.index i)
    exact e ▸ (exists_below s _).choose_spec.1
  · rintro i (x | c)
    · exact unitSource_match _ (m.web i) (.inr x)
    · exact unitSource_match _ (m.web i) (.inl c)

end Vertical
end ExoticS4.Gl2.Tangle
