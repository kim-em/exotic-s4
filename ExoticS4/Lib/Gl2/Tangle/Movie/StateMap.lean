/- Matrices which send states to states (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutStates
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalDistant
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalTurn

/-!
# Matrices which send states to states

A matrix of foams sends a resolution `i` to a resolution `j` if its row at `i` vanishes outside
`j`, and each admissible state at `i` has a single nonzero entry, equal to one. Recuts have this
property at every resolution. So do changes of signs, at the resolutions where the sign is one.
The property is preserved by composition, tensor products and changes of the boundary.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory MovieTool Equiv
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C C' : Type}

namespace FoamCat
variable {X Y Z : FoamCat P k C} {X' Y' : FoamCat P k C'}

/-- Every admissible state has a single nonzero entry in its row, equal to one. -/
def MapsStates (f : X ⟶ Y) : Prop :=
  ∀ σ, X.web.Adm σ → ∃ τ, ∀ υ, f.val σ υ = Web.chi (υ = τ)

theorem IsStateBijection.hom {e : X ≅ Y} (h : IsStateBijection e) : MapsStates e.hom := by
  obtain ⟨b, hb, -⟩ := h
  exact fun σ hσ => ⟨_, hb ⟨σ, hσ⟩⟩

theorem IsStateBijection.inv {e : X ≅ Y} (h : IsStateBijection e) : MapsStates e.inv := h.symm.hom

theorem mapsStates_eqToHom (h : X = Y) : MapsStates (eqToHom h) := by
  subst h
  exact (WebRecut.identity X).isStateBijection.hom

variable [Nontrivial R]

theorem MapsStates.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : MapsStates f) (hg : MapsStates g) :
    MapsStates (f ≫ g) := by
  intro σ hσ
  obtain ⟨τ, hτ⟩ := hf σ hσ
  have ha : Y.web.Adm τ := (f.property.supported σ τ (by
    rw [hτ, Web.chi_pos rfl]
    exact one_ne_zero)).2.1
  obtain ⟨ρ, hρ⟩ := hg τ ha
  refine ⟨ρ, fun υ => ?_⟩
  rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single τ]
  · rw [hτ, Web.chi_pos rfl, one_mul, hρ]
  · intro μ _ hμ
    rw [hτ, Web.chi_neg hμ, zero_mul]
  · simp

omit [Nontrivial R] in
theorem MapsStates.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : MapsStates f) (hg : MapsStates g) :
    MapsStates (FoamCat.tensor.map f g) := by
  intro σ hσ
  obtain ⟨τ, hτ⟩ := hf _ (Web.tensor_adm.mp hσ).1
  obtain ⟨ρ, hρ⟩ := hg _ (Web.tensor_adm.mp hσ).2
  refine ⟨Sum.elim τ ρ, fun υ => ?_⟩
  change f.val (σ ∘ Sum.inl) (υ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (υ ∘ Sum.inr) = _
  refine (congrArg₂ (· * ·) (hτ _) (hρ _)).trans ((Web.chi_mul_chi _ _).trans
    (Web.chi_congr ⟨fun h => ?_, ?_⟩))
  · exact (Sum.elim_comp_inl_inr υ).symm.trans (congrArg₂ Sum.elim h.1 h.2)
  · rintro rfl
    exact ⟨rfl, rfl⟩

omit [Nontrivial R] in
theorem MapsStates.reglue (θ : Perm C) {f : X ⟶ Y} (hf : MapsStates f) :
    MapsStates ((FoamCat.reglue θ).map f) :=
  fun σ hσ => hf σ ((Web.reglue_adm _).mp hσ)

omit [Nontrivial R] in
theorem MapsStates.reindex (ι : C' ↪ C) {f : X ⟶ Y} (hf : MapsStates f) :
    MapsStates ((FoamCat.reindex ι).map f) := by
  intro σ hσ
  obtain ⟨τ, hτ⟩ := hf σ ((Web.reindex_adm _).mp hσ).1
  refine ⟨τ, fun υ => ?_⟩
  change ((X.web.reindex ι).proj ⬝ f.val) σ υ = _
  rw [Web.proj, Matrix.diagonal_mul]
  exact (congrArg (· * f.val σ υ) (Web.chi_pos hσ)).trans ((one_mul _).trans (hτ υ))

end FoamCat

open FoamCat

/-- The row of a matrix at the resolution `i` sends states to states of the resolution `j`. -/
def Sends {X Y : Mat_ (FoamCat P k C)} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) : Prop :=
  (∀ l, l ≠ j → f i l = 0) ∧ MapsStates (f i j)

namespace Sends

theorem id (X : Mat_ (FoamCat P k C)) (i : X.ι) : Sends (𝟙 X) i i :=
  ⟨fun _ h => Mat_.id_apply_of_ne _ _ _ h.symm, by
    rw [Mat_.id_apply_self]
    exact mapsStates_eqToHom rfl⟩

theorem comp [Nontrivial R] {X Y Z : Mat_ (FoamCat P k C)} {f : X ⟶ Y} {g : Y ⟶ Z} {i : X.ι}
    {j : Y.ι} {l : Z.ι} (hf : Sends f i j) (hg : Sends g j l) : Sends (f ≫ g) i l := by
  have h (m : Z.ι) : (f ≫ g) i m = f i j ≫ g j m := by
    classical
    rw [Mat_.comp_apply, Finset.sum_eq_single j]
    · intro t _ ht
      rw [hf.1 t ht, Limits.zero_comp]
    · simp
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [h, hg.1 m hm, Limits.comp_zero]
  · rw [h]
    exact hf.2.comp hg.2

theorem recut {K L : Cx (FoamCat P k C)} (r : CubeRecut K L) (i : K.X.ι) :
    Sends r.iso.hom.f i (r.vertex i) := by
  refine ⟨fun l hl => dite_eq_right hl.symm, ?_⟩
  change MapsStates (r.matrix i (r.vertex i))
  rw [r.matrix_vertex]
  exact (r.term i).isStateBijection.hom

theorem recut_inv {K L : Cx (FoamCat P k C)} (r : CubeRecut K L) (i : K.X.ι) :
    Sends r.iso.inv.f (r.vertex i) i := by
  refine ⟨fun l hl => dite_eq_right fun h => hl (r.vertex.injective h).symm, ?_⟩
  change MapsStates (r.inverse (r.vertex i) i)
  rw [r.inverse_vertex]
  exact (r.term i).isStateBijection.inv

theorem signs (X : Mat_ (FoamCat P k C)) (ε : X.ι → ℤˣ) (i : X.ι) (h : ε i = 1) :
    Sends (Cx.signs X ε) i i := by
  have e (j : X.ι) : Cx.signs X ε i j = (𝟙 X : X ⟶ X) i j := by rw [Cx.signs, h, one_smul]
  exact ⟨fun l hl => (e l).trans ((Sends.id X i).1 l hl), by
    rw [e]
    exact (Sends.id X i).2⟩

theorem tensor {K K' : Cx (FoamCat P k C)} {L L' : Cx (FoamCat P k C')} {e : K ⟶ K'}
    {f : L ⟶ L'} {i : K.X.ι} {i' : K'.X.ι} {j : L.X.ι} {j' : L'.X.ι}
    (he : Sends e.f i i') (hf : Sends f.f j j') :
    Sends (FoamCat.tensor.tensorMap e f).f (i, j) (i', j') := by
  refine ⟨fun l hl => ?_, he.2.tensor hf.2⟩
  change FoamCat.tensor.map (e.f i l.1) (f.f j l.2) = 0
  by_cases h : l.1 = i'
  · rw [hf.1 l.2 fun h' => hl (Prod.ext h h'), Pairing.map_zero_right]
  · rw [he.1 l.1 h, Pairing.map_zero_left]

theorem reglue (θ : Perm C) {K L : Cx (FoamCat P k C)} {f : K ⟶ L} {i : K.X.ι} {j : L.X.ι}
    (h : Sends f.f i j) : Sends ((Cx.map (FoamCat.reglue θ)).map f).f i j :=
  ⟨fun l hl => (congrArg (FoamCat.reglue θ).map (h.1 l hl)).trans (Functor.map_zero _ _ _),
    h.2.reglue θ⟩

theorem reindex (ι : C' ↪ C) {K L : Cx (FoamCat P k C)} {f : K ⟶ L} {i : K.X.ι} {j : L.X.ι}
    (h : Sends f.f i j) : Sends ((Cx.map (FoamCat.reindex ι)).map f).f i j :=
  ⟨fun l hl => (congrArg (FoamCat.reindex ι).map (h.1 l hl)).trans (Functor.map_zero _ _ _),
    h.2.reindex ι⟩

end Sends

/-- An isomorphism and its inverse send states to states between the resolutions `i` and `j`. -/
def Matches {K L : Cx (FoamCat P k C)} (e : K ≅ L) (i : K.X.ι) (j : L.X.ι) : Prop :=
  Sends e.hom.f i j ∧ Sends e.inv.f j i

namespace Matches

variable {K L M : Cx (FoamCat P k C)}

theorem refl (K : Cx (FoamCat P k C)) (i : K.X.ι) : Matches (Iso.refl K) i i :=
  ⟨.id _ _, .id _ _⟩

theorem symm {e : K ≅ L} {i : K.X.ι} {j : L.X.ι} (h : Matches e i j) : Matches e.symm j i :=
  ⟨h.2, h.1⟩

theorem trans [Nontrivial R] {e : K ≅ L} {f : L ≅ M} {i : K.X.ι} {j : L.X.ι} {l : M.X.ι}
    (h : Matches e i j) (h' : Matches f j l) : Matches (e ≪≫ f) i l :=
  ⟨h.1.comp h'.1, h'.2.comp h.2⟩

theorem recut (r : CubeRecut K L) (i : K.X.ι) : Matches r.iso i (r.vertex i) :=
  ⟨.recut r i, .recut_inv r i⟩

theorem changeSigns (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) (i : K.X.ι) (h : ε i = 1) :
    Matches (K.changeSignsIso ε) i i :=
  ⟨.signs _ ε i h, .signs _ ε i h⟩

theorem tensorIso {D D' : Diagram P k C} {E E' : Diagram P k C'} {e : D.complex ≅ D'.complex}
    {f : E.complex ≅ E'.complex} {i : D.complex.X.ι} {i' : D'.complex.X.ι} {j : E.complex.X.ι}
    {j' : E'.complex.X.ι} (he : Matches e i i') (hf : Matches f j j') :
    Matches (Vertical.tensorIso e f) (i, j) (i', j') :=
  ⟨he.1.tensor hf.1, he.2.tensor hf.2⟩

theorem reglue (θ : Perm C) {e : K ≅ L} {i : K.X.ι} {j : L.X.ι} (h : Matches e i j) :
    Matches ((Cx.map (FoamCat.reglue θ)).mapIso e) i j :=
  ⟨h.1.reglue θ, h.2.reglue θ⟩

theorem reindex (ι : C' ↪ C) {e : K ≅ L} {i : K.X.ι} {j : L.X.ι} (h : Matches e i j) :
    Matches ((Cx.map (FoamCat.reindex ι)).mapIso e) i j :=
  ⟨h.1.reindex ι, h.2.reindex ι⟩

/-- Closing a diagram along equal embeddings. -/
theorem close {f g : C' ↪ C} (h : f = g) (D : Diagram P k C) (i : D.complex.X.ι) :
    Matches (eqToIso (congrArg (fun f => (Diagram.close f D).complex) h)) i i := by
  subst h
  exact refl _ _

variable [Nontrivial R] (s : C → Bool) (t : C' → Bool)

theorem turn (A B : Diagram P k C) (a : A.complex.X.ι) (b : B.complex.X.ι)
    (h : A.complex.deg a = 0) : Matches (Vertical.turn s A B) (a, b) (b, a) :=
  (recut (Vertical.turnRecut s A B) (a, b)).trans (changeSigns _ _ _ (by
    change (A.complex.deg a * B.complex.deg b).negOnePow = 1
    rw [h, zero_mul, Int.negOnePow_zero]))

theorem interchange (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C)
    (B' : Diagram P k C') (a : A.complex.X.ι) (b : B.complex.X.ι) (a' : A'.complex.X.ι)
    (b' : B'.complex.X.ι) (h : B.complex.deg b = 0) :
    Matches (Vertical.interchange s t A B A' B') ((a, b), (a', b')) ((a, a'), (b, b')) :=
  (recut (Vertical.interchangeRecut s t A B A' B') ((a, b), (a', b'))).trans
    (changeSigns _ _ _ (by
      change (B.complex.deg b * A'.complex.deg a').negOnePow = 1
      rw [h, zero_mul, Int.negOnePow_zero]))

variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- The exchange of diagrams on disjoint strands, at a resolution of degree zero. -/
theorem distant (A : Diagram P k C) (B : Diagram P k C') (a : A.complex.X.ι) (b : B.complex.X.ι)
    (hb : B.complex.deg b = 0) :
    Matches (Vertical.distant s t A B) ((a, ()), ((), b)) (((), b), (a, ())) :=
  ((interchange s t A (.flat Vertical.strands) (.flat Vertical.strands) B a () () b rfl).trans
    (tensorIso (recut (Vertical.unitBelow s A) a) (recut (Vertical.unitAbove t B) b)).symm).trans
  ((interchange s t (.flat Vertical.strands) B A (.flat Vertical.strands) () b a () hb).trans
    (tensorIso (recut (Vertical.unitAbove s A) a) (recut (Vertical.unitBelow t B) b)).symm).symm

end Matches
end ExoticS4.Gl2.Tangle
