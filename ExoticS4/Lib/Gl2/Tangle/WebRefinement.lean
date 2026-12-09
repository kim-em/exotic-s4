/- Subdividing all resolutions of a cube at once (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramSmoothing
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutSaddle
public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrands
import all ExoticS4.Lib.Gl2.Tangle.Movie.CutStrand

/-!
# Subdivision of a cube

Inserting arcs into a web also subdivides every web obtained from it by surgery. The positions of
the surgeries and the colours of the new arcs are the same for all of them.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.FoamCat
open Equiv CategoryTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C : Type}

private theorem subdivide_web {E : Type} [DecidableEq E] (W : Web C E) (c : E)
    (l : List (E × E)) :
    (⟨(l.map fun p => swap p.1 p.2).prod * W.next, W.out⟩ : Web C E).subdivide c =
      ⟨((l.map (Prod.map (Web.recutTail c) (Web.recutTail c))).map fun p => swap p.1 p.2).prod *
        (W.subdivide c).next, (W.subdivide c).out⟩ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := Web.subdivide_surgery
      (⟨(l.map fun p => swap p.1 p.2).prod * W.next, W.out⟩ : Web C E) c p.1 p.2
    rw [ih] at h
    simp only [Web.surgery, ← mul_assoc] at h
    simpa only [List.map_cons, List.prod_cons, Prod.map_fst, Prod.map_snd] using h

/-- Subdivision commutes with surgery at a list of pairs. -/
theorem subdivide_surgeries (X : FoamCat P k C) (c : X.E) (l : List (X.E × X.E)) :
    FoamCat.subdivide (X.surgeries l) c =
      (X.subdivide c).surgeries (l.map (Prod.map (Web.recutTail c) (Web.recutTail c))) :=
  congrArg₂ (fun W n => (⟨Option X.E, W, n⟩ : FoamCat P k C)) (subdivide_web X.web c l)
    (by simp [subdivide, surgeries])

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A subdivision of a web together with all its surgeries. -/
structure Refinement (X : FoamCat P k C) where
  /-- The subdivided web. -/
  obj : FoamCat P k C
  /-- The arc containing a given new arc. -/
  source : obj.E → X.E
  /-- The new arc at the tail of a given arc. -/
  tail : X.E → obj.E
  source_tail : ∀ a, source (tail a) = a
  /-- The recut after surgery at the pairs of a list. -/
  recut : ∀ l : List (X.E × X.E),
    WebRecut (X.surgeries l) (obj.surgeries (l.map (Prod.map tail tail)))
  isPullback : ∀ l, IsPullback (recut l).iso.hom source
  adm : ∀ l (σ : X.E → Bool), (X.surgeries l).web.Adm σ →
    (obj.surgeries (l.map (Prod.map tail tail))).web.Adm (σ ∘ source)

/-- An equality of webs on the same arcs does not change a pullback matrix. -/
theorem IsPullback.identify {X : FoamCat P k C} {E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} {n l : ℤ} {t : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)} {m : E → X.E}
    (ht : IsPullback t m) (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, l⟩) :
    IsPullback (Y := ⟨E, V, l⟩) (t ≫ eqToHom h) m := by
  cases h
  rw [eqToHom_refl, Category.comp_id]
  exact ht

theorem isPullback_id (X : FoamCat P k C) : IsPullback (𝟙 X) id := by
  intro σ τ
  change X.web.proj σ τ = _
  rw [Web.proj, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl]
    exact Web.chi_congr (and_iff_left rfl).symm
  · rw [ite_eq_right h, Web.chi_neg fun h' => h h'.2.symm]

namespace Refinement

theorem map_id_list {E : Type} (l : List (E × E)) : l = l.map (Prod.map id id) := by
  rw [Prod.map_id, List.map_id]

/-- No subdivision. -/
def refl (X : FoamCat P k C) : Refinement X where
  obj := X
  source := id
  tail := id
  source_tail _ := rfl
  recut l := .identify (congrArg X.surgeries (map_id_list l))
  isPullback l := by
    have h := (isPullback_id (X.surgeries l)).identify (congrArg X.surgeries (map_id_list l))
    rw [Category.id_comp] at h
    exact h
  adm l σ h := by
    rw [← map_id_list]
    exact h

theorem map_tail {X : FoamCat P k C} (r : Refinement X) (c : r.obj.E)
    (l : List (X.E × X.E)) :
    FoamCat.subdivide (r.obj.surgeries (l.map (Prod.map r.tail r.tail))) c =
      (r.obj.subdivide c).surgeries
        (l.map (Prod.map (Web.recutTail c ∘ r.tail) (Web.recutTail c ∘ r.tail))) := by
  rw [subdivide_surgeries, List.map_map, Prod.map_comp_map]

/-- Insert one more arc before `c`. -/
def insert {X : FoamCat P k C} (r : Refinement X) (c : r.obj.E) : Refinement X where
  obj := r.obj.subdivide c
  source := r.source ∘ fun x : Option r.obj.E => x.elim c id
  tail := Web.recutTail c ∘ r.tail
  source_tail a := by
    refine Eq.trans (congrArg r.source ?_) (r.source_tail a)
    by_cases h : r.tail a = c
    · simp [Web.recutTail, h]
    · simp [Web.recutTail, swap_apply_def, h]
  recut l := (r.recut l).then ((WebRecut.subdivide (r.obj.surgeries _) c).then
    (.identify (r.map_tail c l)))
  isPullback l := by
    have h := ((r.isPullback l).comp (isPullback_subdivide (r.obj.surgeries _) c)
      fun σ hσ => r.adm l σ hσ).identify (r.map_tail c l)
    rw [Category.assoc] at h
    exact h
  adm l σ h := by
    have h' : (FoamCat.subdivide (r.obj.surgeries (l.map (Prod.map r.tail r.tail))) c).web.Adm
        ((σ ∘ r.source) ∘ fun x : Option r.obj.E => x.elim c id) :=
      (Web.subdivide_adm _ _ _).mpr ⟨r.adm l σ h, rfl⟩
    have key {Y : FoamCat P k C} {W : Web C Y.E} {n : ℤ} (g : Y = ⟨Y.E, W, n⟩) {τ : Y.E → Bool}
        (hτ : Y.web.Adm τ) : W.Adm τ := by
      obtain ⟨E, V, m⟩ := Y
      cases g
      exact hτ
    exact key (r.map_tail c l) h'

theorem tail_injective {X : FoamCat P k C} (r : Refinement X) : Function.Injective r.tail :=
  Function.LeftInverse.injective r.source_tail

theorem source_surjective {X : FoamCat P k C} (r : Refinement X) :
    Function.Surjective r.source := fun a => ⟨r.tail a, r.source_tail a⟩

end Refinement
end ExoticS4.Gl2.Tangle.FoamCat
