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

`LeftModule.not_primitive_of_cofiber_bound` removes the hypothesis on the regular module from
the nonvanishing of `x`: any right module in `δ ≥ 0` with one nonzero class of `H_δ^0` at `a`
will do, because pairing with a coboundary is zero on cohomology
(`barPairWith_mapH_eq_zero_of_primitive`).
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

/-- **Pairing with a coboundary is zero on cohomology.** If the closed element `x ∈ L c` is a
coboundary, then `m ↦ m ⊗ x` induces the zero map `H (M c) → H (M ⊗^L_C L)`, for every right
module `M`. So one nonzero class in the image of the pairing shows that `x` is not a
coboundary. -/
theorem barPairWith_mapH_eq_zero_of_primitive (M : C.RightModule) (L : C.LeftModule)
    (c : C.Obj) (x : (L.obj c).V) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (h : ∃ w, (L.obj c).d w = x) (ξ : (M.obj c).H) :
    (barPairWith M L c x hx hdeg).mapH ξ = 0 := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  refine ⟨(barPair M L c).f ((M.obj c).sgn m ⊗ₜ[k] w), ?_⟩
  have e : ((M.obj c).tensor (L.obj c)).d ((M.obj c).sgn m ⊗ₜ[k] w) =
      (m ⊗ₜ[k] x : (M.obj c).V ⊗[k] (L.obj c).V) := by
    rw [GComplex.tensor_d_tmul, GComplex.d_sgn, hm, map_zero, neg_zero,
      TensorProduct.zero_tmul, zero_add, GComplex.sgn_sgn, hw]
  exact ((barPair M L c).comm_apply _).symm.trans (congrArg (barPair M L c).f e)

/-- **The cofibre estimate detects that `x` is not a coboundary, with no hypothesis on the
regular module.** If the cofibre of `Hom(a, -) → L`, `f ↦ f • x`, has relative bound zero and
some right module supported in `δ ≥ 0` has a nonzero class of `H_δ^0` at `a`, then `x` is not
a coboundary in `L a`. -/
theorem LeftModule.not_primitive_of_cofiber_bound (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0)
    (N : C.RightModule) (hN : N.CohGE 0) (ξ : (N.obj a).H) (hξ : ξ ∈ (N.obj a).Hδ 0)
    (hne : ξ ≠ 0) : ¬ ∃ w, (L.obj a).d w = x := fun h =>
  hne (L.pair_injective_of_cofiber_bound a x hx hdeg hcof N hN ξ hξ
    (barPairWith_mapH_eq_zero_of_primitive N L a x hx hdeg h ξ))

end ExoticS4.DGCat
