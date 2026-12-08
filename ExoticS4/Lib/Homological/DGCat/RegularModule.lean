/-
The cofibre estimate of Theorem 11.1 (X l.6741-6757) tested on the regular module.
-/
module

public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Strict.BarRightUnit

/-!
# The cofibre bound on the regular module

X l.6753-6757: "Throughout this section `N` may be any right `R'_o`-module. For `N` with
`H_δ^{<0}(N) = 0`, the cofiber estimate gives an injection `H_δ^0(N) → H_δ^0(N ⊗ K)`."
`LeftModule.pair_injective_of_cofiber_bound` is that statement. Here it is specialised to the
regular right module `N = Hom(-, a)`. By the co-Yoneda contraction `Hom(-, a) ⊗^L L ≃ L a`, and
the pairing with `x ∈ L a` becomes the action `f ↦ f • x`. So the estimate says:

> if `Hom(c, a)` has no cohomology in negative `δ` for every `c`, then `H_δ^0 (End a)` acts
> freely on the class of `x` in `H (L a)`.

No hypothesis on `L` other than the cofibre bound is used.

`LeftModule.exists_primitive_of_unit_act` records the elementary companion: an endomorphism
that is invertible on cohomology cannot kill a nonzero class.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Co-Yoneda evaluation of the length-zero pairing with `x` is the action on `x`. -/
theorem coyonedaAug_barPairWith (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) (f : (C.Hom a a).V) :
    (coyonedaAug L a).f ((barPairWith (C.coyoneda a) L a x hx hdeg).f f) = L.actL a a f x :=
  (coyonedaAugV_incl L a 0 _).trans (coyonedaAug0_gen L a a f x)

/-- **The cofibre estimate on the regular module** (X l.6753-6757 with `N = Hom(-, a)`).
If the cofibre of `Hom(a, -) → L`, `f ↦ f • x`, has relative bound zero and the regular right
module at `a` is supported in `δ ≥ 0`, then a class of `H_δ^0 (End a)` that kills `x` on
cohomology is zero. -/
theorem LeftModule.regular_injective_of_cofiber_bound (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0)
    (hreg : (C.coyoneda a).CohGE 0)
    (ξ : (C.Hom a a).H) (hξ : ξ ∈ (C.Hom a a).Hδ 0)
    (h0 : (L.ofElementApp a x hx hdeg a).mapH ξ = 0) : ξ = 0 := by
  refine L.pair_injective_of_cofiber_bound a x hx hdeg hcof (C.coyoneda a) hreg ξ hξ ?_
  apply (coyonedaAug_quasiIso L a).1
  rw [map_zero, ← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := L.ofElementApp a x hx hdeg a)
      (coyonedaAug_barPairWith L a x hx hdeg), h0]

/-- **A unit that kills a class kills nothing else.** If `σ ∘ τ` is the identity of `a` up to
a coboundary, `σ` is closed of bidegree `(0, 0)`, and `τ • x` is a coboundary for a closed
`x ∈ L a`, then `x` is a coboundary. No bound is used. -/
theorem LeftModule.exists_primitive_of_unit_act (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (τ σ : (C.Hom a a).V)
    (hσ : (C.Hom a a).d σ = 0) (hσdeg : σ ∈ (C.Hom a a).deg 0 0)
    (hinv : ∃ z, (C.Hom a a).d z = C.compL a a a σ τ - C.id a)
    (hkill : ∃ v, (L.obj a).d v = L.actL a a τ x) : ∃ w, (L.obj a).d w = x := by
  obtain ⟨z, hz⟩ := hinv
  obtain ⟨v, hv⟩ := hkill
  refine ⟨L.actL a a σ v - L.actL a a z x, ?_⟩
  rw [map_sub, L.d_actL, L.d_actL, hσ, hx, hz, hv, (C.Hom a a).sgn_deg 0 0 _ hσdeg,
    L.actL_actL]
  simp [L.id_actL]

end ExoticS4.DGCat
