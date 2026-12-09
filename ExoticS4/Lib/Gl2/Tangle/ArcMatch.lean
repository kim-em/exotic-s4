/- Changes of cuts at matched resolutions. -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.MirrorMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedComparison

/-!
# Changes of cuts at matched resolutions

Two matched diagrams differ by changes of crossings. If corresponding arcs are subdivided and
relabelled in the same way in both, then the two changes of cuts have the same entries at matched
resolutions.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Diagram
open CategoryTheory Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- A match of two diagrams given by one bijection of arcs for all resolutions. -/
structure ArcMatch (D D' : Diagram P k C) extends D.Match D' where
  /-- The bijection of the arcs of the first smoothings. -/
  arcs : D.smoothing.E ≃ D'.smoothing.E
  arcs_web : ∀ i x, D'.arcs (index i) ((web i).arc x) = arcs (D.arcs i x)

/-- The match with the mirror image. -/
def mirrorArcMatch (D : Diagram P k C) : D.ArcMatch D.mirror :=
  ⟨D.mirrorMatch, D.mirrorArc, D.mirrorWeb_arc⟩

variable {D D' E E' : Diagram P k C}

/-- Two changes of cuts with the same subdivisions and relabellings of arcs, and the same signs. -/
structure Reordering.Agrees (ρ : D.Reordering E) (ρ' : D'.Reordering E') (m : D.ArcMatch D')
    (l : E.ArcMatch E') where
  /-- The bijection of the subdivided arcs. -/
  arc : ρ.right.obj.E ≃ ρ'.right.obj.E
  left : ∀ x, ρ'.left.source (ρ'.arc.symm (arc x)) = m.arcs (ρ.left.source (ρ.arc.symm x))
  right : ∀ x, ρ'.right.source (arc x) = l.arcs (ρ.right.source x)
  vertex : ∀ i, ρ'.vertex (m.index i) = l.index (ρ.vertex i)
  sign : ∀ i, ρ'.sign (l.index i) = ρ.sign i

/-- The entries of a change of cuts compare the colours of the subdivided arcs. -/
theorem Reordering.iso_val (ρ : D.Reordering E) (i : D.complex.X.ι) (j : E.complex.X.ι)
    (σ : (D.complex.X.X i).E → Bool) (τ : (E.complex.X.X j).E → Bool) :
    (ρ.iso.hom.f i j).val σ τ = (((ρ.sign j : ℤˣ) : ℤ) : R) * Web.chi (ρ.vertex i = j ∧
      (D.complex.X.X i).web.Adm σ ∧ (E.complex.X.X j).web.Adm τ ∧
        ∀ x, σ ((D.arcs i).symm (ρ.left.source (ρ.arc.symm x))) =
          τ ((E.arcs j).symm (ρ.right.source x))) := by
  have e : ρ.iso.hom.f i j = ρ.sign j • ρ.recut.matrix i j :=
    Cx.comp_signs ρ.sign ρ.recut.matrix i j
  have hs (f : D.complex.X.X i ⟶ E.complex.X.X j) : (ρ.sign j • f).val σ τ =
      (((ρ.sign j : ℤˣ) : ℤ) : R) * f.val σ τ := by
    rcases Int.units_eq_one_or (ρ.sign j) with h | h
    · rw [h, one_smul, Units.val_one, Int.cast_one, one_mul]
    · rw [h, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul]
      rfl
  let M : D.complex.X.X i ⟶ E.complex.X.X j := ρ.recut.matrix i j
  refine (congrArg (fun f : D.complex.X.X i ⟶ E.complex.X.X j => f.val σ τ) e).trans
    ((hs M).trans (congrArg (_ * ·) ?_))
  by_cases h : ρ.vertex i = j
  · subst h
    have hm : ρ.recut.matrix i (ρ.vertex i) = (ρ.term i).iso.hom := ρ.recut.matrix_vertex i
    refine (congrArg (fun f : D.complex.X.X i ⟶ E.complex.X.X (ρ.vertex i) => f.val σ τ)
      hm).trans ?_
    by_cases hτ : (E.complex.X.X (ρ.vertex i)).web.Adm τ
    · rw [ρ.term_val i σ τ hτ]
      exact Web.chi_congr ⟨fun h => ⟨rfl, h.1, hτ, congrFun h.2⟩, fun h => ⟨h.2.1, funext h.2.2.2⟩⟩
    · rw [Web.chi_neg fun h => hτ h.2.2.1]
      exact not_not.mp fun h => hτ ((ρ.term i).iso.hom.property.supported _ _ h).2.1
  · rw [Web.chi_neg fun h' => h h'.1]
    have hz : ρ.recut.matrix i j = 0 := by
      have h' : ¬ ρ.recut.vertex i = j := h
      simp [MovieTool.CubeRecut.matrix, h']
    exact congrArg (fun f : D.complex.X.X i ⟶ E.complex.X.X j => f.val σ τ) hz

private theorem ArcMatch.symm_arcs (m : D.ArcMatch D') (i : D.complex.X.ι) (y : D.smoothing.E) :
    (m.web i).arc.symm ((D'.arcs (m.index i)).symm (m.arcs y)) = (D.arcs i).symm y := by
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, m.arcs_web, Equiv.apply_symm_apply]

/-- Changes of cuts which agree on the arcs have the same entries at matched resolutions. -/
theorem Reordering.Agrees.pullback {ρ : D.Reordering E} {ρ' : D'.Reordering E'} {m : D.ArcMatch D'}
    {l : E.ArcMatch E'} (h : ρ.Agrees ρ' m l) :
    m.toMatch.pullback l.toMatch ρ'.iso.hom.f = FoamCat.forgetDegree.mapMat_.map ρ.iso.hom.f := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  refine (ρ'.iso_val (m.index i) (l.index j) (σ ∘ (m.web i).arc.symm)
    (τ ∘ (l.web j).arc.symm)).trans (Eq.trans ?_ (ρ.iso_val i j σ τ).symm)
  refine congrArg₂ (· * ·) (congrArg (fun u : ℤˣ => ((u : ℤ) : R)) (h.sign j))
    (Web.chi_congr (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · exact (Eq.congr_left (h.vertex i)).trans l.index.injective.eq_iff
  · refine ((m.web i).adm _).symm.trans (Eq.to_iff (congrArg _ ?_))
    exact funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
  · refine ((l.web j).adm _).symm.trans (Eq.to_iff (congrArg _ ?_))
    exact funext fun x => congrArg τ ((l.web j).arc.symm_apply_apply x)
  · rw [← h.arc.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [h.left, h.right]
    exact Eq.to_iff (congrArg₂ (· = ·) (congrArg σ (m.symm_arcs i _))
      (congrArg τ (l.symm_arcs j _)))

end ExoticS4.Gl2.Tangle.Diagram
