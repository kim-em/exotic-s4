/- The resolutions of the crossings under the changes of cuts of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteMove

/-!
# The state of three neighbouring crossings

The changes of cuts around an RIII move of the sweep keep the resolution of each crossing. Hence
they keep the type and the state of a web (MWW Definition 3.6).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree Movie.MM6 Movie.MM10
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype S] [DecidableEq S]

/-- If a matrix preserves labels and is invertible, then its inverse preserves them. -/
theorem Preserves.inverse {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} {T : Type*}
    {s : M.ι → T} {t : N.ι → T} {f : M ⟶ N} {g : N ⟶ M} (h : Preserves s t f) (hfg : f ≫ g = 𝟙 M)
    (hgf : g ≫ f = 𝟙 N) : Preserves t s g := by
  classical
  let g' : N ⟶ M := fun j i => if t j = s i then g j i else 0
  have hg : f ≫ g' = 𝟙 M := by
    funext i l
    rw [Mat_.comp_apply]
    by_cases e : s i = s l
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        ((Mat_.comp_apply f g i l).symm.trans (congrFun₂ hfg i l))
      by_cases hz : f i j = 0
      · rw [hz, Limits.zero_comp, Limits.zero_comp]
      · exact congrArg (f i j ≫ ·) (ite_eq_left ((h i j hz).symm.trans e))
    · rw [Mat_.id_apply_of_ne _ _ _ fun a => e (congrArg s a)]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hz : f i j = 0
      · rw [hz, Limits.zero_comp]
      · exact (congrArg (f i j ≫ ·) (ite_eq_right fun a => e ((h i j hz).trans a))).trans
          Limits.comp_zero
  have e : g = g' := by
    rw [← Category.comp_id g, ← hg, ← Category.assoc, hgf, Category.id_comp]
  intro j i hn
  by_contra ht
  exact hn ((congrFun₂ e j i).trans (ite_eq_right ht))

/-- Stacking beside parallel strands keeps the resolutions of both diagrams. -/
theorem besideStack_preserves (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    (A A' : Diagram P k B) {T : Type*} (g : A.complex.X.ι × A'.complex.X.ι → T) :
    Preserves (fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
      (fun i : (A.complex.X.ι × A'.complex.X.ι) × Unit => g i.1)
      (besideStack e q t A A').hom.f := by
  let F : Diagram P k S := strandsDiagram
  have h₁ := preserves_recut (reindexRecut (Sum.elim q t) e (A.tensor F) (A'.tensor F))
    (s := fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
    (t := fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
    fun _ => rfl
  have h₂ := preserves_localState (interchange_preserves t q A A' F F g)
    (DiagramContext.close e.toEmbedding .hole)
  have h₃ : Preserves (fun i : (A.complex.X.ι × A'.complex.X.ι) × (Unit × Unit) => g i.1)
      (fun i : (A.complex.X.ι × A'.complex.X.ι) × Unit => g i.1)
      ((DiagramContext.close e.toEmbedding (.right (stack q A A') .hole)).map
        (X := stack t F F) (Y := F) (unitBelow t F).iso.inv).f := fun i j h =>
    congrArg g (congrArg Prod.fst ((DiagramContext.close e.toEmbedding
      (.right (stack q A A') .hole)).map_preserves_spectator
        (X := stack t F F) (Y := F) (unitBelow t F).iso.inv i j h))
  exact h₁.comp (h₂.comp h₃)

/-- Stacking three diagrams beside parallel strands keeps their resolutions. -/
theorem besideStackThree_preserves (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    (A₁ A₂ A₃ : Diagram P k B) {T : Type*}
    (g : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) ×
        (A₃.complex.X.ι × Unit) => g ((i.1.1.1, i.1.2.1), i.2.1))
      (fun i : ((A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι) × Unit => g i.1)
      (besideStackThree e q t A₁ A₂ A₃).hom.f := by
  let H : DiagramContext P k C C := .close (boundary (Sum.elim q t ∘ e))
    (.reglue (sumComm C C) (.left .hole (beside e A₃)))
  have h₁ : Preserves (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) ×
        (A₃.complex.X.ι × Unit) => g ((i.1.1.1, i.1.2.1), i.2.1))
      (fun i : ((A₁.complex.X.ι × A₂.complex.X.ι) × Unit) × (A₃.complex.X.ι × Unit) =>
        g (i.1.1, i.2.1))
      (H.map (X := stack (Sum.elim q t ∘ e) (beside e A₁) (beside e A₂))
        (Y := beside e (stack q A₁ A₂)) (besideStack e q t A₁ A₂).hom).f := fun i j h => by
    have a := preserves_localState (besideStack_preserves e q t A₁ A₂ id) H i j h
    have b := H.map_preserves_spectator (X := stack (Sum.elim q t ∘ e) (beside e A₁) (beside e A₂))
      (Y := beside e (stack q A₁ A₂)) (besideStack e q t A₁ A₂).hom i j h
    exact congrArg g (Prod.ext a (congrArg (fun x => x.2.1) b))
  exact h₁.comp (besideStack_preserves e q t (stack q A₁ A₂) A₃ g)

/-- Changing the outgoing ends to equal ones keeps the resolutions. -/
theorem stacksIso_preserves {f g : Fin 3 ↪ Fin 3 ⊕ Fin 3} (h : f = g)
    (A₁ A₂ A₃ : Diagram P k (Fin 3)) {T : Type*}
    (l : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves l l (stacksIso h A₁ A₂ A₃).hom.f := by
  subst h
  intro i j hn
  by_contra hl
  exact hn (Mat_.id_apply_of_ne _ i j fun a => hl (congrArg l a))

/-- The change of cuts to a placed stack keeps the resolution of each diagram. -/
theorem placedStack_preserves (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (A₁ A₂ A₃ : Diagram P k (Fin 3))
    {T : Type*} (l : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) ×
        (A₃.complex.X.ι × Unit) => l ((i.1.1.1, i.1.2.1), i.2.1))
      (fun i : ((A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι) × Unit => l i.1)
      (placedStack e t A₁ A₂ A₃).hom.f :=
  (besideStackThree_preserves e localTop t A₁ A₂ A₃ l).comp
    (preserves_localState (stacksIso_preserves boundary_localTop A₁ A₂ A₃ l) (siteContext e))

/-- The inverse change of cuts also keeps the resolution of each diagram. -/
theorem placedStack_inv_preserves (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    (A₁ A₂ A₃ : Diagram P k (Fin 3)) {T : Type*}
    (l : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves (fun i : ((A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι) × Unit => l i.1)
      (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) × (A₃.complex.X.ι × Unit) =>
        l ((i.1.1.1, i.1.2.1), i.2.1)) (placedStack e t A₁ A₂ A₃).inv.f :=
  (placedStack_preserves e t A₁ A₂ A₃ l).inverse
    (congrArg Cx.Hom.f (placedStack e t A₁ A₂ A₃).hom_inv_id)
    (congrArg Cx.Hom.f (placedStack e t A₁ A₂ A₃).inv_hom_id)

end ExoticS4.Gl2.Tangle.SweepAround
