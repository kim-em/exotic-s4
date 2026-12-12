/- Signs between front and back maps in matched exteriors. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteComparison

/-!
# Signs between front and back maps in matched exteriors

The other external crossings of the sweep lie in the exterior of an RIII move. If the local front
and back maps agree up to a sign in equal external degree, then so do the placed maps, with the sign
of the local resolutions (MWW Proposition 3.13, lines 686–694).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D : Type} {X X' Y Y' : Diagram P k C}
  {H H' : DiagramContext P k C D}

/-- An external degree of the exterior and one of the local diagram. -/
def addDegree (H : DiagramContext P k C D) (Z : Diagram P k C) (a : H.SpectatorState → ℤ)
    (p : Z.complex.X.ι → ℤ) (i : (H.plug Z).complex.X.ι) : ℤ :=
  a (H.spectatorState Z i) + p (H.localState Z i)

/-- A placed filtered map is filtered. -/
theorem Filtered.placed {p : X.complex.X.ι → ℤ} {p' : Y.complex.X.ι → ℤ}
    {φ : X.complex ⟶ Y.complex} (h : Filtered p p' φ.f) (a : H.SpectatorState → ℤ) :
    Filtered (addDegree H X a p) (addDegree H Y a p') (H.map φ).f := fun i j hn =>
  add_le_add (congrArg a (H.map_preserves_spectator φ i j hn)).le
    (h _ _ (H.map_local_ne_zero φ i j hn))

private theorem zero_of_local {φ : X.complex ⟶ Y.complex} {i : (H.plug X).complex.X.ι}
    {j : (H.plug Y).complex.X.ι} (h : φ.f (H.localState X i) (H.localState Y j) = 0) :
    (H.map φ).f i j = 0 := not_not.mp fun hn => H.map_local_ne_zero φ i j hn h

private theorem comp_arc {E F : Type} (e : E ≃ F) (σ : E → Bool) : (σ ∘ e.symm) ∘ e = σ :=
  funext fun x => congrArg σ (e.symm_apply_apply x)

private theorem comp_arc_symm {E F : Type} (e : E ≃ F) (σ : F → Bool) : (σ ∘ e) ∘ e.symm = σ :=
  funext fun x => congrArg σ (e.apply_symm_apply x)

/-- A placed back map vanishes at matched resolutions where the local one does. -/
theorem back_eq_zero (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
    {ψ : X'.complex ⟶ Y'.complex} {i : (H.plug X).complex.X.ι} {j : (H.plug Y).complex.X.ι}
    (hz : H.spectatorState X i = H.spectatorState Y j →
      m.pullback l ψ.f (H.localState X i) (H.localState Y j) = 0) :
    (h.plug m).pullback (h.plug l) (H'.map ψ).f i j = 0 := by
  by_contra hn
  have h' := Diagram.Match.pullback_ne_zero hn
  have e := hz (h.spectator.injective ((h.spectatorState_plug m i).symm.trans
    ((H'.map_preserves_spectator ψ _ _ h').trans (h.spectatorState_plug l j))))
  have hl := H'.map_local_ne_zero ψ _ _ h'
  rw [h.localState_plug m i, h.localState_plug l j] at hl
  refine hl (FoamCat.hom_ext (funext fun σ => funext fun τ => ?_))
  have e' := congrArg (fun f => f.val (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc)) e
  exact (congrArg₂ (ψ.f (m.index _) (l.index _)).val (comp_arc_symm (m.web _).arc σ)
    (comp_arc_symm (l.web _).arc τ)).symm.trans e'

private theorem placed_smul (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {i : (H.plug X).complex.X.ι}
    {j : (H.plug Y).complex.X.ι} (c : ℤ)
    (hc : (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) (H.localState X i)
        (H.localState Y j) = c • m.pullback l ψ.f (H.localState X i) (H.localState Y j)) :
    (FoamCat.forgetDegree.mapMat_.map (H.map φ).f : webs (H.plug X) ⟶ webs (H.plug Y)) i j =
      c • (h.plug m).pullback (h.plug l) (H'.map ψ).f i j := by
  have hv {E : Type} {U V : SupportedCat P k E} (f : U ⟶ V) (σ τ) :
      (c • f).val σ τ = (c : R) * f.val σ τ := zsmul_eq_mul _ _
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  have key := h.map_entry m l φ ψ (c : R) i j (fun σ τ => by
    have e := congrArg (fun f => f.val (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc)) hc
    exact e.trans ((hv _ _ _).trans (congrArg ((c : R) * ·)
      (congrArg₂ (ψ.f (m.index _) (l.index _)).val (comp_arc_symm (m.web _).arc σ)
        (comp_arc_symm (l.web _).arc τ)))))
    (σ ∘ ((h.plug m).web i).arc.symm) (τ ∘ ((h.plug l).web j).arc.symm)
  exact ((congrArg₂ ((H.map φ).f i j).val (comp_arc _ σ) (comp_arc _ τ)).symm.trans key).trans
    (hv ((h.plug m).pullback (h.plug l) (H'.map ψ).f i j) σ τ).symm

/-- Local front and back maps which agree up to a sign in equal external degree, placed in matched
exteriors (MWW Proposition 3.13, lines 686–694). -/
theorem placed_sign (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    (ε : X.complex.X.ι → Y.complex.X.ι → ℤ) (hε : ∀ i j, ε i j * ε i j = 1)
    (hs : gradePart (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f) =
      fun i j => ε i j • gradePart (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f) i j)
    (a b : H.SpectatorState → ℤ) (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι) :
    gradePart (M := webs (H.plug X)) (N := webs (H.plug Y)) (addDegree H X a p) (addDegree H Y a p')
        (FoamCat.forgetDegree.mapMat_.map (H.map φ).f) i j =
      ε (H.localState X i) (H.localState Y j) •
        gradePart (M := webs (H.plug X)) (N := webs (H.plug Y)) (addDegree H X b q)
          (addDegree H Y b q') ((h.plug m).pullback (h.plug l) (H'.map ψ).f) i j := by
  have hs' := congrFun₂ hs (H.localState X i) (H.localState Y j)
  have front (hz : φ.f (H.localState X i) (H.localState Y j) = 0) :
      (FoamCat.forgetDegree.mapMat_.map (H.map φ).f : webs (H.plug X) ⟶ webs (H.plug Y)) i j = 0 :=
    (congrArg FoamCat.forgetDegree.map (zero_of_local hz)).trans (Functor.map_zero _ _ _)
  by_cases e : H.spectatorState X i = H.spectatorState Y j
  · have d (a : H.SpectatorState → ℤ) (u : X.complex.X.ι → ℤ) (v : Y.complex.X.ι → ℤ) :
        addDegree H X a u i = addDegree H Y a v j ↔
          u (H.localState X i) = v (H.localState Y j) := by
      unfold addDegree
      rw [e, add_right_inj]
    simp only [gradePart] at hs' ⊢
    simp only [d]
    by_cases h₁ : p (H.localState X i) = p' (H.localState Y j) <;>
      by_cases h₂ : q (H.localState X i) = q' (H.localState Y j)
    · rw [ite_eq_left h₁, ite_eq_left h₂] at hs' ⊢
      exact placed_smul m l h _ hs'
    · rw [ite_eq_left h₁, ite_eq_right h₂, smul_zero] at hs' ⊢
      exact front (FoamCat.hom_ext (funext fun σ => funext fun τ =>
        congrArg (fun f : (webs X).X (H.localState X i) ⟶ (webs Y).X (H.localState Y j) =>
          f.val σ τ) hs'))
    · rw [ite_eq_right h₁, ite_eq_left h₂] at hs' ⊢
      have z := congrArg (ε (H.localState X i) (H.localState Y j) • ·) hs'
      simp only [smul_zero, smul_smul, hε, one_smul] at z
      rw [back_eq_zero m l h fun _ => z.symm, smul_zero]
    · rw [ite_eq_right h₁, ite_eq_right h₂, smul_zero]
  · have z₁ : (H.map φ).f i j = 0 := not_not.mp fun hn => e (H.map_preserves_spectator φ i j hn)
    have z₂ : (FoamCat.forgetDegree.mapMat_.map (H.map φ).f :
        webs (H.plug X) ⟶ webs (H.plug Y)) i j = 0 :=
      (congrArg FoamCat.forgetDegree.map z₁).trans (Functor.map_zero _ _ _)
    have z₃ := back_eq_zero m l h (ψ := ψ) (i := i) (j := j) fun a => (e a).elim
    simp only [gradePart, z₂, z₃, ite_self, smul_zero]

end ExoticS4.Gl2.Tangle.SweepAround
