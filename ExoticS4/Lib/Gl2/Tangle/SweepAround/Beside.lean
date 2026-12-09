/- Diagrams beside parallel strands at matched resolutions. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.MatchParity
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedR2

/-!
# Diagrams beside parallel strands

Each crossing of the sweep diagrams (MWW (3.1)) lies beside parallel strands. Two such diagrams can
be stacked before the strands are added. This change of cuts has the same entries at matched
resolutions of the front and back diagrams.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype S] [DecidableEq S]

/-- Two maps with the same entries at matched resolutions. -/
def SameEntries {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (f : X.complex.X ⟶ Y.complex.X) (f' : X'.complex.X ⟶ Y'.complex.X) : Prop :=
  m.pullback l f' = FoamCat.forgetDegree.mapMat_.map f

namespace SameEntries
variable {X X' Y Y' Z Z' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'} {q : Z.Match Z'}

theorem entry {f : X.complex.X ⟶ Y.complex.X} {f' : X'.complex.X ⟶ Y'.complex.X}
    (h : SameEntries m l f f') (i j σ τ) : (f' (m.index i) (l.index j)).val
      (σ ∘ (m.web i).arc.symm) (τ ∘ (l.web j).arc.symm) = (f i j).val σ τ :=
  congrArg (fun a => (a i j).val σ τ) h

theorem comp {f : X.complex.X ⟶ Y.complex.X} {f' : X'.complex.X ⟶ Y'.complex.X}
    {g : Y.complex.X ⟶ Z.complex.X} {g' : Y'.complex.X ⟶ Z'.complex.X}
    (hf : SameEntries m l f f') (hg : SameEntries l q g g') :
    SameEntries m q (f ≫ g) (f' ≫ g') :=
  (m.pullback_comp l q f' g').symm.trans ((congrArg₂ (· ≫ ·) hf hg).trans
    (FoamCat.forgetDegree.mapMat_.map_comp f g).symm)

/-- The inverses of changes of cuts with the same entries have the same entries. -/
theorem recut_inverse {r : CubeRecut X.complex Y.complex} {r' : CubeRecut X'.complex Y'.complex}
    (h : SameEntries m l r.matrix r'.matrix) : SameEntries l m r.inverse r'.inverse :=
  funext fun j => funext fun i => Subtype.ext (funext fun τ => funext fun σ =>
    (TransposeSign.recut r' (m.index i) (l.index j) _ _).trans
      ((congrArg (1 * ·) (h.entry i j σ τ)).trans (TransposeSign.recut r i j σ τ).symm))

/-- Maps with the same entries, placed in matched exteriors. -/
theorem map {φ : X.complex ⟶ Y.complex} {φ' : X'.complex ⟶ Y'.complex}
    (h : SameEntries m l φ.f φ'.f) {D : Type} {H H' : DiagramContext P k C D} (a : H.Match H') :
    SameEntries (a.plug m) (a.plug l) (H.map φ).f (H'.map φ').f := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  have hc {U V : Diagram P k C} (n : U.Match V) (u) (ρ : (V.complex.X.X (n.index u)).E → Bool) :
      (ρ ∘ (n.web u).arc) ∘ (n.web u).arc.symm = ρ :=
    funext fun x => congrArg ρ ((n.web u).arc.apply_symm_apply x)
  have hd {U V : Diagram P k D} (n : U.Match V) (u) (ρ : (U.complex.X.X u).E → Bool) :
      (ρ ∘ (n.web u).arc.symm) ∘ (n.web u).arc = ρ :=
    funext fun x => congrArg ρ ((n.web u).arc.symm_apply_apply x)
  have key := a.map_entry m l φ φ' 1 i j (fun σ τ => by
    have e := h.entry (H.localState X i) (H.localState Y j) (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc)
    rw [hc, hc] at e
    rw [one_mul]
    exact e.symm) (σ ∘ ((a.plug m).web i).arc.symm) (τ ∘ ((a.plug l).web j).arc.symm)
  exact (key.trans (one_mul _)).symm.trans (congrArg₂ ((H.map φ).f i j).val
    (hd (a.plug m) i σ) (hd (a.plug l) j τ))

/-- The identity has the same entries at matched resolutions. -/
theorem id (m : X.Match X') : SameEntries m m (𝟙 X.complex.X) (𝟙 X'.complex.X) := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  have h := m.id_entry i j (σ ∘ (m.web i).arc.symm) (τ ∘ (m.web j).arc.symm)
  have hd (u) (ρ : (X.complex.X.X u).E → Bool) : (ρ ∘ (m.web u).arc.symm) ∘ (m.web u).arc = ρ :=
    funext fun x => congrArg ρ ((m.web u).arc.symm_apply_apply x)
  exact h.symm.trans (congrArg₂ ((𝟙 X.complex.X : X.complex.X ⟶ X.complex.X) i j).val
    (hd i σ) (hd j τ))

/-- The inverses of isomorphisms with the same entries have the same entries. -/
theorem inv {φ : X.complex ≅ Y.complex} {φ' : X'.complex ≅ Y'.complex}
    (h : SameEntries m l φ.hom.f φ'.hom.f) : SameEntries l m φ.inv.f φ'.inv.f := by
  have e₁ : φ.inv.f ≫ φ.hom.f = 𝟙 _ := congrArg Cx.Hom.f φ.inv_hom_id
  have e₂ : φ'.hom.f ≫ φ'.inv.f = 𝟙 _ := congrArg Cx.Hom.f φ'.hom_inv_id
  let F := FoamCat.forgetDegree (P := P) (k := k) (C := C) |>.mapMat_
  have a : F.map φ.inv.f ≫ F.map φ.hom.f = 𝟙 _ :=
    (F.map_comp _ _).symm.trans ((congrArg F.map e₁).trans (F.map_id _))
  have b : F.map φ.hom.f ≫ l.pullback m φ'.inv.f = 𝟙 _ :=
    (congrArg (· ≫ l.pullback m φ'.inv.f) h.symm).trans ((m.pullback_comp l m _ _).trans
      ((congrArg (m.pullback m) e₂).trans ((SameEntries.id m).trans (F.map_id _))))
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ l.pullback m φ'.inv.f) a.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (F.map φ.inv.f ≫ ·) b).trans (Category.comp_id _))))

end SameEntries

/-- A diagram beside parallel strands. -/
def beside (e : C ≃ B ⊕ S) (A : Diagram P k B) : Diagram P k C :=
  .close e.toEmbedding (.tensor A strandsDiagram)

/-- Matched diagrams beside parallel strands are matched. -/
def besideMatch (e : C ≃ B ⊕ S) {A A' : Diagram P k B} (m : A.Match A') :
    (beside e A).Match (beside e A') := (m.tensor (.refl strandsDiagram)).close e.toEmbedding

/-- Two diagrams beside the same parallel strands can be stacked before the strands are added. -/
def besideStack (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool) (A A' : Diagram P k B) :
    (stack (Sum.elim q t ∘ e) (beside e A) (beside e A')).complex ≅
      (beside e (stack q A A')).complex :=
  (reindexRecut (Sum.elim q t) e (A.tensor strandsDiagram) (A'.tensor strandsDiagram)).iso ≪≫
    (DiagramContext.close e.toEmbedding .hole).mapIso
      (X := stack (Sum.elim q t) (A.tensor strandsDiagram) (A'.tensor strandsDiagram))
      (Y := (stack q A A').tensor (stack t strandsDiagram strandsDiagram))
      (interchange q t A strandsDiagram A' strandsDiagram) ≪≫
    (DiagramContext.close e.toEmbedding (.right (stack q A A') .hole)).mapIso
      (X := stack t strandsDiagram strandsDiagram) (Y := strandsDiagram)
      (unitBelow t strandsDiagram).iso.symm

/-- Renumbering the cuts of a stack has the same entries at matched resolutions. -/
theorem sameEntries_reindex {C₁ : Type} (s : C₁ → Bool) (e : C ≃ C₁) {D D' E E' : Diagram P k C₁}
    (m : D.Match D') (l : E.Match E') :
    SameEntries (stackMatch (s ∘ e) (m.close e.toEmbedding) (l.close e.toEmbedding))
      ((stackMatch s m l).close e.toEmbedding) (reindexRecut s e D E).matrix
      (reindexRecut s e D' E').matrix := by
  have h (X Y : FoamCat P k C₁) : FoamCat.IsPullback (reindexTerm s e X Y).iso.hom id := by
    intro σ τ
    exact relabel_val (X := object (s ∘ e) (renumber e X) (renumber e Y)) (Equiv.refl _)
      (object_reindex s e X Y) σ τ
  refine Diagram.Match.pullback_recut _ _ (reindexRecut s e D E) (reindexRecut s e D' E')
    (fun _ => rfl) (fun _ => id) (fun _ => id) (fun _ => h _ _) (fun i => ?_) fun _ _ => rfl
  have a := (reindexRecut s e D' E').matrix_vertex
    ((stackMatch (s ∘ e) (m.close e.toEmbedding) (l.close e.toEmbedding)).index i)
  exact a ▸ h _ _

/-- Stacking beside parallel strands has the same entries at matched resolutions. -/
theorem besideStack_sameEntries (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    {A A₁ A' A₁' : Diagram P k B} (a : A.Match A₁) (a' : A'.Match A₁') (ha' : a'.SameParity) :
    SameEntries (stackMatch (Sum.elim q t ∘ e) (besideMatch e a) (besideMatch e a'))
      (besideMatch e (stackMatch q a a')) (besideStack e q t A A').hom.f
      (besideStack e q t A₁ A₁').hom.f := by
  let o : (strandsDiagram (P := P) (k := k) (C := S)).Match strandsDiagram := .refl _
  have h₁ := sameEntries_reindex (Sum.elim q t) e (a.tensor o) (a'.tensor o)
  have h₂ : SameEntries _ _ (interchange q t A strandsDiagram A' strandsDiagram).hom.f
      (interchange q t A₁ strandsDiagram A₁' strandsDiagram).hom.f :=
    pullback_interchange q t a o a' o (.refl _) ha'
  have h₃ : SameEntries _ _ (unitBelow t (strandsDiagram (P := P) (k := k))).inverse
    (unitBelow t strandsDiagram).inverse := SameEntries.recut_inverse (pullback_unitBelow t o)
  have k₂ := h₂.map (.close e.toEmbedding .hole)
  have k₃ := SameEntries.map (φ := (unitBelow t strandsDiagram).iso.inv)
    (φ' := (unitBelow t strandsDiagram).iso.inv) h₃
    (.close e.toEmbedding (.right (stackMatch q a a') .hole))
  exact h₁.comp (k₂.comp k₃)

end ExoticS4.Gl2.Tangle.SweepAround
