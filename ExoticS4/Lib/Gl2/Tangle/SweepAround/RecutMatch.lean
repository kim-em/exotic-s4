/- Changes of cuts of stacks at matched resolutions. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalUnit
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedComparison

/-!
# Changes of cuts of stacks at matched resolutions

The front and back diagrams of the sweep are matched (MWW lines 446–495). Changes of cuts with
corresponding maps of arcs have the same entries in both. This applies to the reassociation of
stacks, to the insertion of parallel strands and to the interchange of stacks with diagrams side by
side. The Koszul signs of the interchange agree because matched resolutions have degrees of the
same parity.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv MovieTool
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C C' : Type}

/-- Changes of cuts with corresponding maps of arcs have the same entries at matched webs. -/
theorem recut_entry {K K' L L' : Cx (FoamCat P k C)} (f : K.X.ι ≃ K'.X.ι) (g : L.X.ι ≃ L'.X.ι)
    (m : ∀ i, (K.X.X i).WebMatch (K'.X.X (f i))) (l : ∀ j, (L.X.X j).WebMatch (L'.X.X (g j)))
    (r : CubeRecut K L) (r' : CubeRecut K' L') (hv : ∀ i, r'.vertex (f i) = g (r.vertex i))
    (μ : ∀ i, (L.X.X (r.vertex i)).E → (K.X.X i).E)
    (μ' : ∀ i, (L'.X.X (g (r.vertex i))).E → (K'.X.X (f i)).E)
    (h : ∀ i, FoamCat.IsPullback (r.term i).iso.hom (μ i))
    (h' : ∀ i, FoamCat.IsPullback (r'.matrix (f i) (g (r.vertex i))) (μ' i))
    (hμ : ∀ i x, μ' i ((l (r.vertex i)).arc x) = (m i).arc (μ i x)) (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool) :
    (r'.matrix (f i) (g j)).val (σ ∘ (m i).arc.symm) (τ ∘ (l j).arc.symm) =
      (r.matrix i j).val σ τ := by
  by_cases e : r.vertex i = j
  · subst e
    rw [r.matrix_vertex]
    have hs : (σ ∘ (m i).arc.symm) ∘ (m i).arc = σ :=
      funext fun x => congrArg σ ((m i).arc.symm_apply_apply x)
    refine (h' i _ _).trans (Eq.trans (Web.chi_congr (and_congr ?_ ?_)) (h i σ τ).symm)
    · exact ((m i).adm _).symm.trans (Eq.to_iff (congrArg _ hs))
    · rw [funext_iff, funext_iff, ← (l (r.vertex i)).arc.forall_congr_right]
      refine forall_congr' fun x => ?_
      simp only [Function.comp_apply, hμ, Equiv.symm_apply_apply]
  · have e' : ¬ r'.vertex (f i) = g j := fun a => e (g.injective ((hv i).symm.trans a))
    have z : r.matrix i j = 0 := by simp [CubeRecut.matrix, e]
    have z' : r'.matrix (f i) (g j) = 0 := by simp [CubeRecut.matrix, e']
    rw [z, z']
    rfl

/-- Changes of cuts with corresponding maps of arcs agree at matched resolutions. -/
theorem Diagram.Match.pullback_recut {D D' E E' : Diagram P k C} (m : D.Match D') (l : E.Match E')
    (r : CubeRecut D.complex E.complex) (r' : CubeRecut D'.complex E'.complex)
    (hv : ∀ i, r'.vertex (m.index i) = l.index (r.vertex i))
    (μ : ∀ i, (E.complex.X.X (r.vertex i)).E → (D.complex.X.X i).E)
    (μ' : ∀ i, (E'.complex.X.X (l.index (r.vertex i))).E → (D'.complex.X.X (m.index i)).E)
    (h : ∀ i, FoamCat.IsPullback (r.term i).iso.hom (μ i))
    (h' : ∀ i, FoamCat.IsPullback (r'.matrix (m.index i) (l.index (r.vertex i))) (μ' i))
    (hμ : ∀ i x, μ' i ((l.web (r.vertex i)).arc x) = (m.web i).arc (μ i x)) :
    m.pullback l r'.matrix = FoamCat.forgetDegree.mapMat_.map r.matrix :=
  funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ =>
    recut_entry m.index l.index m.web l.web r r' hv μ μ' h h' hμ i j σ τ)

/-- Matched resolutions have homological degrees of the same parity. -/
def Diagram.Match.SameParity {D D' : Diagram P k C} (m : D.Match D') : Prop :=
  ∀ i, (D'.complex.deg (m.index i)).negOnePow = (D.complex.deg i).negOnePow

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

section Interchange
variable (t : C' → Bool)

/-- The sign of a product depends only on the parities of the factors. -/
theorem negOnePow_mul_congr {a b a' b' : ℤ} (h : a.negOnePow = a'.negOnePow)
    (h' : b.negOnePow = b'.negOnePow) : (a * b).negOnePow = (a' * b').negOnePow := by
  rw [Int.negOnePow_eq_iff] at h h' ⊢
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  exact (h.mul_right _).add (h'.mul_left _)

/-- The Koszul signs agree at matched resolutions. -/
theorem koszul_match {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (a : A.Match A₁) (b : B.Match B₁) (a' : A'.Match A₁') (b' : B'.Match B₁')
    (hb : b.SameParity) (ha' : a'.SameParity)
    (p : ((stack s A A').tensor (stack t B B')).complex.X.ι) :
    koszul s t A₁ B₁ A₁' B₁' (((stackMatch s a a').tensor (stackMatch t b b')).index p) =
      koszul s t A B A' B' p :=
  negOnePow_mul_congr (hb p.2.1) (ha' p.1.2)

private theorem interchange_val (A A' : Diagram P k C) (B B' : Diagram P k C')
    (i : (stack (Sum.elim s t) (A.tensor B) (A'.tensor B')).complex.X.ι)
    (j : ((stack s A A').tensor (stack t B B')).complex.X.ι) (σ τ) :
    ((interchange s t A B A' B').hom.f i j).val σ τ =
      (((koszul s t A B A' B' j : ℤˣ) : ℤ) : R) *
        ((interchangeRecut s t A B A' B').matrix i j).val σ τ := by
  have e : (interchange s t A B A' B').hom.f i j =
      koszul s t A B A' B' j • (interchangeRecut s t A B A' B').matrix i j :=
    Cx.comp_signs (koszul s t A B A' B') (interchangeRecut s t A B A' B').matrix i j
  refine (congrArg (fun f => f.val σ τ) e).trans ?_
  rcases Int.units_eq_one_or (koszul s t A B A' B' j) with h | h
  · rw [h, one_smul, Units.val_one, Int.cast_one, one_mul]
  · rw [h, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    rfl

private theorem interchange_isPullback (X X' : FoamCat P k C) (Y Y' : FoamCat P k C') :
    FoamCat.IsPullback (interchangeTerm s t X Y X' Y').iso.hom
      (sumSumSumComm X.E Y.E X'.E Y'.E).symm := by
  intro σ τ
  refine (relabel_val
    (X := object (Sum.elim s t) (FoamCat.tensorObj X Y) (FoamCat.tensorObj X' Y'))
    (sumSumSumComm X.E Y.E X'.E Y'.E)
    (object_interchange s t X Y X' Y') σ τ).trans (Web.chi_congr (and_congr_right fun _ => ?_))
  exact ((sumSumSumComm X.E Y.E X'.E Y'.E).eq_comp_symm τ σ).symm

/-- The interchange has the same entries at matched resolutions. -/
theorem pullback_interchange {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (a : A.Match A₁) (b : B.Match B₁) (a' : A'.Match A₁') (b' : B'.Match B₁')
    (hb : b.SameParity) (ha' : a'.SameParity) :
    (stackMatch (Sum.elim s t) (a.tensor b) (a'.tensor b')).pullback
      ((stackMatch s a a').tensor (stackMatch t b b')) (interchange s t A₁ B₁ A₁' B₁').hom.f =
      FoamCat.forgetDegree.mapMat_.map (interchange s t A B A' B').hom.f := by
  let m := stackMatch (Sum.elim s t) (a.tensor b) (a'.tensor b')
  let l := (stackMatch s a a').tensor (stackMatch t b b')
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  refine (interchange_val s t A₁ A₁' B₁ B₁' (m.index i) (l.index j) _ _).trans
    (Eq.trans ?_ (interchange_val s t A A' B B' i j σ τ).symm)
  refine congrArg₂ (· * ·) (congrArg (fun u : ℤˣ => ((u : ℤ) : R))
    (koszul_match s t a b a' b' hb ha' j)) ?_
  refine recut_entry (L := ((stack s A A').tensor (stack t B B')).complex.changeSigns
      (koszul s t A B A' B')) (L' := ((stack s A₁ A₁').tensor (stack t B₁ B₁')).complex.changeSigns
      (koszul s t A₁ B₁ A₁' B₁')) m.index l.index m.web l.web (interchangeRecut s t A B A' B')
    (interchangeRecut s t A₁ B₁ A₁' B₁') (fun _ => rfl) (fun _ => (sumSumSumComm _ _ _ _).symm)
    (fun _ => (sumSumSumComm _ _ _ _).symm) (fun _ => interchange_isPullback s t _ _ _ _)
    (fun i => ?_) ?_ i j σ τ
  · have e := (interchangeRecut s t A₁ B₁ A₁' B₁').matrix_vertex (m.index i)
    exact e ▸ interchange_isPullback s t _ _ _ _
  · rintro i ((x | x) | (x | x)) <;> rfl

end Interchange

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

/-- Inserting strands above has the same entries at matched resolutions. -/
theorem pullback_unitAbove {D D' : Diagram P k C} (m : D.Match D') :
    m.pullback (stackMatch s (.refl (.flat strands)) m) (unitAbove s D').matrix =
      FoamCat.forgetDegree.mapMat_.map (unitAbove s D).matrix := by
  refine Diagram.Match.pullback_recut _ _ (unitAbove s D) (unitAbove s D') (fun _ => rfl)
    (fun i => unitSource s (D.complex.X.X i).web ∘ (Equiv.refl _).symm)
    (fun i => unitSource s (D'.complex.X.X (m.index i)).web ∘ (Equiv.refl _).symm)
    (fun i => (exists_above s _).choose_spec.1) (fun i => ?_) ?_
  · have e := (unitAbove s D').matrix_vertex (m.index i)
    exact e ▸ (exists_above s _).choose_spec.1
  · rintro i (c | x)
    · exact unitSource_match _ (m.web i) (.inl c)
    · exact unitSource_match _ (m.web i) (.inr x)

end Vertical
end ExoticS4.Gl2.Tangle
