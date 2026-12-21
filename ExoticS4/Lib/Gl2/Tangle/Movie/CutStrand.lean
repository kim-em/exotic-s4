/- Cutting a strand at the boundary (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# Subdivision at a boundary cut

Inserting an arc next to a boundary cut of a web is a subdivision. The new arc lies on either
side of the cut. The matrix of such a recut pulls colourings back along a map of arcs, and
matrices of this kind compose.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv
open scoped Web

namespace Web
variable {C E : Type} [DecidableEq E]

/-- Insert an arc at the cut `c`. The new arc carries the outgoing end when `outer` holds. -/
def cutStrand (W : Web C E) (c : C) (outer : Bool) : Web C (Option E) :=
  ⟨optionCongr W.next * swap none (some (W.out c)),
    if outer then (W.out.trans Function.Embedding.some).trans
      (swap none (some (W.out c))).toEmbedding
    else W.out.trans Function.Embedding.some⟩

/-- An arc inserted after the outgoing end subdivides the arc following the cut. -/
theorem subdivide_next_out (W : Web C E) (c : C) :
    W.subdivide (W.next (W.out c)) = W.cutStrand c false := by
  refine Web.ext (Equiv.ext fun x => ?_) rfl
  change swap (some (W.next (W.out c))) none (optionCongr W.next x) =
    optionCongr W.next (swap none (some (W.out c)) x)
  rw [swap_comm, ← (optionCongr W.next).apply_symm_apply none,
    show some (W.next (W.out c)) = optionCongr W.next (some (W.out c)) from rfl,
    ← (optionCongr W.next).injective.swap_apply]
  rfl

/-- An arc inserted before the outgoing end subdivides the arc at the cut. -/
theorem subdivide_out (W : Web C E) (c : C) :
    (W.subdivide (W.out c)).relabel (swap none (some (W.out c))) = W.cutStrand c true := by
  refine Web.ext (Equiv.ext fun x => ?_) rfl
  change swap none (some (W.out c)) (swap (some (W.out c)) none
    (optionCongr W.next ((swap none (some (W.out c))).symm x))) = _
  rw [swap_comm (some (W.out c)) none, swap_apply_self, symm_swap]
  rfl

/-- The old arc whose colour the inserted arc carries. -/
def cutSource (W : Web C E) (c : C) (outer : Bool) : Option E → E :=
  fun x => x.elim (if outer then W.out c else W.next (W.out c)) id

/-- The inserted arc continues to the arc following the cut. -/
theorem cutStrand_next_none (W : Web C E) (c : C) (outer : Bool) :
    (W.cutStrand c outer).next none = some (W.next (W.out c)) := by
  change optionCongr W.next (swap none (some (W.out c)) none) = _
  rw [swap_apply_left]
  rfl

/-- The arc at the cut continues to the inserted arc. -/
theorem cutStrand_next_out (W : Web C E) (c : C) (outer : Bool) :
    (W.cutStrand c outer).next (some (W.out c)) = none := by
  change optionCongr W.next (swap none (some (W.out c)) (some (W.out c))) = _
  rw [swap_apply_right]
  rfl

/-- All other successors are unchanged. -/
theorem cutStrand_next_of_ne (W : Web C E) (c : C) (outer : Bool) {p : E} (hp : p ≠ W.out c) :
    (W.cutStrand c outer).next (some p) = some (W.next p) := by
  change optionCongr W.next (swap none (some (W.out c)) (some p)) = _
  rw [swap_apply_of_ne_of_ne (Option.some_ne_none p) fun h => hp (Option.some_injective _ h)]
  rfl

/-- The outgoing end at the cut. -/
theorem cutStrand_out_self (W : Web C E) (c : C) (outer : Bool) :
    (W.cutStrand c outer).out c = if outer then none else some (W.out c) := by
  cases outer
  · rfl
  · exact swap_apply_right none (some (W.out c))

/-- The other outgoing ends are unchanged. -/
theorem cutStrand_out_of_ne (W : Web C E) {c d : C} (outer : Bool) (h : d ≠ c) :
    (W.cutStrand c outer).out d = some (W.out d) := by
  cases outer
  · rfl
  · exact swap_apply_of_ne_of_ne (Option.some_ne_none _)
      fun hd => h (W.out.injective (Option.some_injective _ hd))

omit [DecidableEq E] in
private theorem extend_eq (a : E) (σ : E → Bool) :
    extend (σ a) σ = σ ∘ fun x : Option E => x.elim a id :=
  funext fun x => by cases x <;> rfl

/-- Pulling back a state to the web with an inserted arc gives a state. -/
theorem cutStrand_adm (W : Web C E) (c : C) (outer : Bool) {σ : E → Bool} (h : W.Adm σ) :
    (W.cutStrand c outer).Adm (σ ∘ W.cutSource c outer) := by
  cases outer
  · rw [← subdivide_next_out, subdivide_adm]
    exact ⟨h, rfl⟩
  · rw [← subdivide_out, relabel_adm, subdivide_adm]
    refine ⟨?_, ?_⟩
    · convert h using 1
      funext x
      by_cases hx : x = W.out c
      · subst hx
        simp [cutSource]
      · simp [cutSource, swap_apply_of_ne_of_ne, hx]
    · simp [cutSource]

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

namespace FoamCat

/-- A foam whose matrix pulls admissible colourings back along a map of arcs. -/
def IsPullback {X Y : FoamCat P k C} (t : X ⟶ Y) (m : Y.E → X.E) : Prop :=
  ∀ σ τ, t.val σ τ = Web.chi (X.web.Adm σ ∧ τ = σ ∘ m)

/-- Pullback matrices compose. -/
theorem IsPullback.comp {X Y Z : FoamCat P k C} {t : X ⟶ Y} {s : Y ⟶ Z} {m : Y.E → X.E}
    {n : Z.E → Y.E} (ht : IsPullback t m) (hs : IsPullback s n)
    (ha : ∀ σ, X.web.Adm σ → Y.web.Adm (σ ∘ m)) : IsPullback (t ≫ s) (m ∘ n) := by
  intro σ τ
  rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (σ ∘ m)]
  · rw [ht, hs]
    by_cases h : X.web.Adm σ
    · rw [Web.chi_pos ⟨h, rfl⟩, one_mul]
      exact Web.chi_congr (and_congr_left fun _ => iff_of_true (ha σ h) h)
    · rw [Web.chi_neg fun hn => h hn.1, zero_mul, Web.chi_neg fun hn => h hn.1]
  · intro ρ _ hρ
    rw [ht, Web.chi_neg fun h => hρ h.2, zero_mul]
  · simp

/-- Insert an arc at a boundary cut, with the quantum shift unchanged. -/
def cutStrand (X : FoamCat P k C) (c : C) (outer : Bool) : FoamCat P k C :=
  ⟨Option X.E, X.web.cutStrand c outer, X.shift⟩

/-- Inserting an arc at a boundary cut is a finite recut. -/
def cutRecut (X : FoamCat P k C) (c : C) (outer : Bool) : WebRecut X (X.cutStrand c outer) :=
  match outer with
  | false => (WebRecut.subdivide X (X.web.next (X.web.out c))).then (.identify
      (congrArg (fun W => (⟨Option X.E, W, X.shift⟩ : FoamCat P k C))
        (X.web.subdivide_next_out c)))
  | true => (WebRecut.subdivide X (X.web.out c)).then
      ((WebRecut.relabel (X.subdivide (X.web.out c)) (swap none (some (X.web.out c)))).then
        (.identify (congrArg (fun W => (⟨Option X.E, W, X.shift⟩ : FoamCat P k C))
          (X.web.subdivide_out c))))

private theorem isPullback_comp_eqToHom {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} {n : ℤ} (h : W = V)
    (t : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) (m : E → X.E) (ht : IsPullback t m) :
    IsPullback (Y := ⟨E, V, n⟩)
      (t ≫ eqToHom (congrArg (fun W => (⟨E, W, n⟩ : FoamCat P k C)) h)) m := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact ht

private theorem isPullback_subdivide (X : FoamCat P k C) (a : X.E) :
    IsPullback (X.subdivisionIso a).hom (fun x : Option X.E => x.elim a id) := by
  intro σ τ
  rw [← Web.extend_eq]
  rfl

/-- Relabelling pulls colourings back along the inverse labels. -/
theorem isPullback_relabel (X : FoamCat P k C) {E : Type} [Fintype E] [DecidableEq E]
    (e : X.E ≃ E) : IsPullback (X.relabelIso e).hom e.symm := by
  intro σ τ
  refine Web.chi_congr (and_congr_right fun _ => ?_)
  constructor
  · rintro rfl
    exact funext fun x => congrArg τ (e.apply_symm_apply x).symm
  · rintro rfl
    exact funext fun x => congrArg σ (e.symm_apply_apply x)

/-- The recut at a boundary cut pulls colourings back along `cutSource`. -/
theorem isPullback_cutRecut (X : FoamCat P k C) (c : C) (outer : Bool) :
    IsPullback (X.cutRecut c outer).iso.hom (X.web.cutSource c outer) := by
  cases outer
  · exact isPullback_comp_eqToHom (X.web.subdivide_next_out c) _ _ (isPullback_subdivide X _)
  · have h := (isPullback_subdivide X (X.web.out c)).comp
      (isPullback_relabel (X.subdivide (X.web.out c)) (swap none (some (X.web.out c))))
      fun σ hσ => (Web.subdivide_adm _ _ _).mpr ⟨hσ, rfl⟩
    have hm : (fun x : Option X.E => x.elim (X.web.out c) id) ∘
        (swap none (some (X.web.out c))).symm = X.web.cutSource c true := by
      funext x
      rcases x with _ | x
      · simp [Web.cutSource]
      · by_cases hx : x = X.web.out c
        · subst hx
          simp [Web.cutSource]
        · simp [Web.cutSource, swap_apply_of_ne_of_ne, hx]
    have h' := isPullback_comp_eqToHom (X.web.subdivide_out c) _ _
      ((congrArg (IsPullback _) hm).mp h)
    rw [Category.assoc] at h'
    exact h'

/-- The boundary-subdivision cylinder uses the same colouring pullback after
a simultaneous quantum shift (F l.1274–1283). -/
private theorem cutRecut_shift (X : FoamCat P k C) (c : C) (outer : Bool) (q : ℤ) :
    ((shiftObj X q).cutRecut c outer).iso.hom =
      shiftMap q (X.cutRecut c outer).iso.hom := by
  apply FoamCat.hom_ext
  exact funext fun σ => funext fun τ =>
    (isPullback_cutRecut (shiftObj X q) c outer σ τ).trans
      (isPullback_cutRecut X c outer σ τ).symm

/-- Move the subdivision from after the cut to before it by removing it
and inserting it on the other side (F l.1274–1283). -/
def moveSubdivisionAcrossCut (X : FoamCat P k C) (c : C) :
    WebRecut (X.cutStrand c false) (X.cutStrand c true) :=
  (X.cutRecut c false).reverse.then (X.cutRecut c true)

/-- The same change of subdivision is available at any common quantum
shift of the two webs (F l.1274–1283). -/
theorem moveSubdivisionAcrossCut_shift (X : FoamCat P k C) (c : C) (q : ℤ) :
    ((shiftObj X q).moveSubdivisionAcrossCut c).iso.hom =
      shiftMap q (X.moveSubdivisionAcrossCut c).iso.hom := by
  have h (outer : Bool) : ((shiftObj X q).cutRecut c outer).iso =
      (shiftFunctor P k C q).mapIso (X.cutRecut c outer).iso :=
    Iso.ext (cutRecut_shift X c outer q)
  change ((shiftObj X q).cutRecut c false).iso.inv ≫
      ((shiftObj X q).cutRecut c true).iso.hom =
    (shiftFunctor P k C q).map ((X.cutRecut c false).iso.inv ≫ (X.cutRecut c true).iso.hom)
  simp only [h, Functor.mapIso_inv, Functor.mapIso_hom, Functor.map_comp]

end FoamCat
end ExoticS4.Gl2.Tangle
