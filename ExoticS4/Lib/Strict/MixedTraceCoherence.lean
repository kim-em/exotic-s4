/-
Coherence of relative reassociation and stacking under cyclic closure.
F l.263–266, 427–438, 549–576, 661–662.
-/
module

public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.TraceShuffleCoherence

/-!
# Relative and cyclic bar comparisons

Relative reassociation acts on the cyclic coefficient, preserving the outer
bar letters. The pentagon and a strict square for stacking coefficients
then induce the corresponding identities on the full normalized chains.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat DirectSum TensorProduct
open Bimodule (Hom associatorHom associatorHom_pentagon)

variable {k : Type} [CommRing k]

open Classical in
/-- A coefficient map leaves every newly prepended reduced cyclic letter in place
(F l.263–266). -/
theorem tailMap_prepend {C : DGCat k} {P Q : Bimodule C C} (φ : Hom P Q)
    (a : C.Obj) (n : ℕ) (b c : C.Obj) (f : (C.Hom b c).V) (x : Tail P a n b) :
    tailMap φ a (n + 1) c (prepend P a n b c f x) =
      prepend Q a n b c f (tailMap φ a n b x) := by
  unfold prepend
  refine (DirectSum.lmap_lof
    (fun d => TensorProduct.map (LinearMap.id : Reduced C d c →ₗ[k] Reduced C d c)
      (tailMap φ a n d)) b _).trans ?_
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]

open Classical in
/-- Apply a strict coefficient comparison in the specified cyclic summand and
length (F l.263–266, 427–438). -/
theorem mapHom_sumIncl_tail {C : DGCat k} {P Q : Bimodule C C} (φ : Hom P Q)
    (n : ℕ) (a : C.Obj) (z : Tail P a n a) :
    (mapHom φ).f (GComplex.sumIncl (layerComplex P) n
      (GComplex.sumIncl (fun b => normalizedTail P b n b) a z)) =
      GComplex.sumIncl (layerComplex Q) n
        (GComplex.sumIncl (fun b => normalizedTail Q b n b) a (tailMap φ a n a z)) := by
  change map φ (GComplex.sumIncl (layerComplex P) n
    (GComplex.sumIncl (fun b => normalizedTail P b n b) a z)) = _
  have hl (W : Bimodule C C) (w : Layer W n) :
      GComplex.sumIncl (layerComplex W) n w = DirectSum.lof k ℕ (Layer W) n w :=
    lof_dec_irrel (N := Layer W) _ instDecidableEqNat n w
  rw [hl, hl, map, DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof k ℕ (Layer Q) n)
    (DirectSum.lmap_lof (fun b => tailMap φ b n b) a z)

/-- Reassociation of four pieces under any fixed cyclic closing functor satisfies
the pentagon as an equality of bigraded chain maps (F l.263–266, 661–662). -/
theorem reassociateRelative_pentagon {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (S : Bimodule D E)
    (T : DGFunctor A E) :
    (reassociateRelative P Q (R.tensor S) T).comp (reassociateRelative (P.tensor Q) R S T) =
      (mapHom (((Hom.id P).tensor (associatorHom Q R S)).restrictTarget T)).comp
        ((reassociateRelative P (Q.tensor R) S T).comp
          (mapHom (((associatorHom P Q R).tensor (Hom.id S)).restrictTarget T))) := by
  simp only [reassociateRelative, ← mapHom_comp]
  change mapHom (((associatorHom P Q (R.tensor S)).comp
      (associatorHom (P.tensor Q) R S)).restrictTarget T) =
    mapHom ((((Hom.id P).tensor (associatorHom Q R S)).comp
      ((associatorHom P (Q.tensor R) S).comp
        ((associatorHom P Q R).tensor (Hom.id S)))).restrictTarget T)
  exact congrArg (fun φ => mapHom (φ.restrictTarget T)) (associatorHom_pentagon P Q R S)

private theorem pushHom_congr {A B : DGCat k} {F G : DGFunctor A B}
    {P : Bimodule A A} {Q : Bimodule B B}
    {φ : Hom P ((Q.restrictSource F).restrictTarget F)}
    {ψ : Hom P ((Q.restrictSource G).restrictTarget G)}
    (h : F = G) (hφ : HEq φ ψ) : pushHom φ = pushHom ψ := by
  cases h
  exact congrArg (fun f => pushHom f) (eq_of_heq hφ)

/-- A strict square on stacking coefficients gives the signed stacking square on all
cyclic strings, even if the coefficients themselves are relative bars (F l.549–576).
The equation on seam functors specifies the common index of the two composites. -/
theorem shuffle_stack_natural {A A' B B' C C' : DGCat k}
    (F : DGFunctor A A') (G : DGFunctor B B') (H : DGFunctor C C')
    (S : DGFunctor (A.tensor B) C) (S' : DGFunctor (A'.tensor B') C')
    {P : Bimodule A A} {Q : Bimodule B B} {R : Bimodule C C}
    {P' : Bimodule A' A'} {Q' : Bimodule B' B'} {R' : Bimodule C' C'}
    (φ : Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Hom Q ((Q'.restrictSource G).restrictTarget G))
    (χ : Hom R ((R'.restrictSource H).restrictTarget H))
    (stack : Hom (P.boxtimes Q) ((R.restrictSource S).restrictTarget S))
    (stack' : Hom (P'.boxtimes Q') ((R'.restrictSource S').restrictTarget S'))
    (hseam : H.compFunctor S = S'.compFunctor (F.tensor G))
    (hcoeff : HEq (compPushCoefficient stack χ)
      (compPushCoefficient (φ.boxtimesAlong F G ψ) stack')) :
    ((pushHom χ).comp ((pushHom stack).comp (shuffle P Q))) =
      ((pushHom stack').comp ((shuffle P' Q').comp ((pushHom φ).tensorMap (pushHom ψ)))) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  let z := (shuffle P Q).f (x ⊗ₜ[k] y)
  change (pushHom χ).f ((pushHom stack).f z) =
    (pushHom stack').f ((shuffle P' Q').f ((pushHom φ).f x ⊗ₜ[k] (pushHom ψ).f y))
  rw [← shuffle_natural F G φ ψ x y]
  exact congrArg (fun f => f.f z) ((pushHom_comp stack χ).symm.trans
    ((pushHom_congr hseam hcoeff).trans (pushHom_comp (φ.boxtimesAlong F G ψ) stack')))

end ExoticS4.Strict.Trace
