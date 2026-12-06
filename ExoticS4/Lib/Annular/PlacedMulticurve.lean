module

public import ExoticS4.Lib.Annular.ResolvedMulticurve
public import ExoticS4.Lib.Annular.ResolutionTowers

/-!
# From resolved annular charts to finite foam cones

A placement of an isolated disk identifies the web with a *bare circle*
on its complement. The signed foam maps then supply both quantum shifts.
A placement of parallel cores specifies the terminal webs (X 1748–1751,
3931–3933, F 3944–3948).
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory ExoticS4.Annular Metric Set
variable {R k B : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {ι : Type*} (C : ι → Set ℂ)
  (W : Finset ι → FoamCat P k B) (S : FoamCat P k B → Prop)

/-- Local geometric inputs for placing a resolved annular family. The disk
comparison only exposes the isolated circle. Its splitting is computed in Lean. -/
structure MulticurvePlacement : Prop where
  disk : ∀ {s : Finset ι} {i : ι} (fresh : i ∉ s) (e : ℂ ≃ₜ ℂ),
    e '' sphere 0 1 = C i → 0 ∉ e '' closedBall 0 1 →
    (∀ j ∈ s, Disjoint (C j) (e '' closedBall 0 1)) →
    ∀ q : ℤ, Nonempty (((W (Finset.cons i s fresh)).shiftBy q) ≅ ((W s).shiftBy q).circleObject)
  cores : ∀ s : Finset ι, (∀ i ∈ s, ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ e '' sphere 0 1 = C i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → HasCoreCollar (C i) (C j) ∨ HasCoreCollar (C j) (C i)) →
    ∀ q : ℤ, S ((W s).shiftBy q)

/-- Any finite disjoint embedded family with the two local placements is generated
by parallel cores. The choice of an empty disk is derived from the embedding. -/
theorem placedMulticurve_mem (place : MulticurvePlacement C W S) (s : Finset ι)
    (jordan : ∀ i ∈ s, TauCeti.IsJordanCurve (C i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ C i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) (q n : ℤ) :
    Cx.FiniteWebCones S (Cx.single ((W s).shiftBy q) n) := by
  have reduction := multicurveReduction C s jordan avoids separate
  clear jordan avoids separate
  induction reduction generalizing q n with
  | cores s charts parallel => exact .cell _ _ (place.cores s charts parallel q)
  | @disk s i fresh chart boundary puncture clear _ rest =>
    obtain ⟨e⟩ := place.disk fresh chart boundary puncture clear q
    let X := (W s).shiftBy q
    let cut := (Mat_.embedding _).mapIso e ≪≫ X.delooping
    let exp := Cx.expandIso (Cx.single _ n) (fun _ => X.circlePair) (fun _ => cut)
    apply Cx.FiniteWebCones.iso exp.symm
    apply Cx.finiteWebCones_of_terms
    intro ⟨_, b⟩ m
    cases b
    · change Cx.FiniteWebCones S (Cx.single (X.shiftBy 1) m)
      simpa [X, shiftBy, add_assoc] using rest (q + 1) m
    · change Cx.FiniteWebCones S (Cx.single (X.shiftBy (-1)) m)
      simpa [X, shiftBy, add_assoc] using rest (q + (-1)) m

end ExoticS4.Gl2.Tangle.FoamCat
