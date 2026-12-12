/- Front and back maps which agree up to a sign in equal external degree. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.LabelScale
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RowComparison

/-!
# Agreement up to a sign in equal external degree

The conclusion of MWW Lemma 3.12 and Proposition 3.13 (lines 672–694) for one RIII move: the front
and back maps are filtered, and in equal external degree they agree at matched resolutions up to a
sign. This is kept by matched exteriors and by changes of cuts which keep the resolutions.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {B C : Type}

/-- Filtered front and back maps which agree up to the sign `ε` in equal external degree. -/
structure SignedAgreement {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (ψ : X'.complex ⟶ Y'.complex) (p q : X.complex.X.ι → ℤ)
    (p' q' : Y.complex.X.ι → ℤ) (ε : X.complex.X.ι → Y.complex.X.ι → ℤ) : Prop where
  front_filtered : Filtered (M := webs X) (N := webs Y) p p'
    (FoamCat.forgetDegree.mapMat_.map φ.f)
  back_filtered : Filtered (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f)
  agree : gradePart (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f) =
    fun i j => ε i j • gradePart (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f) i j

/-- The agreement in matched exteriors, between changes of cuts which keep the resolutions. -/
theorem SignedAgreement.conj {X X' Y Y' : Diagram P k B} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {p q : X.complex.X.ι → ℤ}
    {p' q' : Y.complex.X.ι → ℤ} {ε : X.complex.X.ι → Y.complex.X.ι → ℤ}
    (c : SignedAgreement m l φ ψ p q p' q' ε) (hε : ∀ i j, ε i j * ε i j = 1)
    {K K' : DiagramContext P k B C} (κ : K.Match K') {U U' V V' : Diagram P k C} {μ : U.Match U'}
    {ν : V.Match V'} {u : U.complex ≅ (K.plug X).complex} {u' : U'.complex ≅ (K'.plug X').complex}
    {v : V.complex ≅ (K.plug Y).complex} {v' : V'.complex ≅ (K'.plug Y').complex}
    (hu : SameEntries μ (κ.plug m) u.hom.f u'.hom.f)
    (hv : SameEntries ν (κ.plug l) v.hom.f v'.hom.f) {s : U.complex.X.ι → X.complex.X.ι}
    {t : V.complex.X.ι → Y.complex.X.ι} (hs : Preserves s (K.localState X) u.hom.f)
    (ht : Preserves t (K.localState Y) v.hom.f) :
    SignedAgreement μ ν (u.hom ≫ K.map φ ≫ v.inv) (u'.hom ≫ K'.map ψ ≫ v'.inv)
      (fun i => p (s i)) (fun i => q (s i)) (fun i => p' (t i)) (fun i => q' (t i))
      (fun i j => ε (s i) (t j)) := by
  have ht' : Preserves (K.localState Y) t v.inv.f := ht.inverse
    (congrArg Cx.Hom.f v.hom_inv_id) (congrArg Cx.Hom.f v.inv_hom_id)
  have front := conj_front u v (K.map φ)
  have back : μ.pullback ν (u'.hom ≫ K'.map ψ ≫ v'.inv).f =
      FoamCat.forgetDegree.mapMat_.map u.hom.f ≫ (κ.plug m).pullback (κ.plug l) (K'.map ψ).f ≫
        FoamCat.forgetDegree.mapMat_.map v.inv.f :=
    ((μ.pullback_comp (κ.plug m) ν u'.hom.f ((K'.map ψ).f ≫ v'.inv.f)).symm.trans
      (congrArg₂ (· ≫ ·) hu (((κ.plug m).pullback_comp (κ.plug l) ν (K'.map ψ).f
        v'.inv.f).symm.trans (congrArg (_ ≫ ·) hv.inv))))
  have hf : Filtered (M := webs (K.plug X)) (N := webs (K.plug Y)) (fun i => p (K.localState X i))
      (fun i => p' (K.localState Y i)) (FoamCat.forgetDegree.mapMat_.map (K.map φ).f) :=
    fun i j hn => filtered_of_forget c.front_filtered _ _ (K.map_local_ne_zero φ i j fun hz =>
      hn ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _)))
  have hg : Filtered (M := webs (K.plug X)) (N := webs (K.plug Y)) (fun i => q (K.localState X i))
      (fun i => q' (K.localState Y i)) ((κ.plug m).pullback (κ.plug l) (K'.map ψ).f) :=
    fun i j hn => c.back_filtered _ _ fun hz => hn (back_eq_zero m l κ fun _ => hz)
  have ha : gradePart (M := webs (K.plug X)) (N := webs (K.plug Y))
      (fun i => p (K.localState X i)) (fun i => p' (K.localState Y i))
      (FoamCat.forgetDegree.mapMat_.map (K.map φ).f) = fun i j =>
        ε (K.localState X i) (K.localState Y j) • gradePart (M := webs (K.plug X))
          (N := webs (K.plug Y)) (fun i => q (K.localState X i)) (fun i => q' (K.localState Y i))
          ((κ.plug m).pullback (κ.plug l) (K'.map ψ).f) i j := by
    have z (Z : Diagram P k B) (w : Z.complex.X.ι → ℤ) :
        addDegree K Z (fun _ => 0) w = fun i => w (K.localState Z i) := funext fun _ => zero_add _
    have h := funext fun i => funext fun j =>
      placed_sign m l κ ε hε c.agree (fun _ => 0) (fun _ => 0) i j
    rw [z, z, z, z] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [← front]
    exact filtered_conj hs.forget ht'.forget hf
  · rw [back]
    exact filtered_conj hs.forget ht'.forget hg
  · rw [← front, back]
    exact gradePart_conj hs.forget ht'.forget ha

end ExoticS4.Gl2.Tangle.SweepAround
