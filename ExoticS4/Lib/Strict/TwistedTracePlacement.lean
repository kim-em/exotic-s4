/-
Collar placement on normalized twisted traces.
F l.263–266; X l.5871–5898.
-/
module

public import ExoticS4.Lib.Strict.TracePushforward
public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.TraceShuffleNormalized
public import ExoticS4.Lib.Homological.Filtration

/-!
# Equivariant placement on twisted traces

A dg placement functor and a closed, strictly natural comparison of the
two return transports give a map on normalized twisted traces. The cyclic
coefficient is sent by placement and then by postcomposition with the
return comparison. For a product of input categories the shuffle puts
both strings on the same cut before applying this map.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat GComplex TensorProduct

variable {k : Type} [Field k] {C D E : DGCat k}

section Push

variable (F : DGFunctor C D) (S : DGFunctor C C) (T : DGFunctor D D)
  (η : (F.compFunctor S).NatQuasiIso (T.compFunctor F))

/-- Apply placement to the coefficient and compose with the chosen return.
Naturality holds in each coefficient slot separately (X l.5872–5874, 5894–5898). -/
def equivariantCoefficient :
    Bimodule.Hom ((Bimodule.diagonal C).twist S)
      ((((Bimodule.diagonal D).twist T).restrictSource F).restrictTarget F) where
  app a b := (D.postComp (η.η b) (η.η_closed b) (η.η_deg b) (F.obj a)).comp (F.map a (S.obj b))
  natural_right a b d x f := by
    change D.compL (F.obj a) (F.obj (S.obj d)) (T.obj (F.obj d)) (η.η d)
      ((F.map a (S.obj d)).f (C.compL a b (S.obj d) x f)) =
      D.compL (F.obj a) (F.obj b) (T.obj (F.obj d))
        (D.compL (F.obj b) (F.obj (S.obj d)) (T.obj (F.obj d)) (η.η d)
          ((F.map b (S.obj d)).f x)) ((F.map a b).f f)
    rw [show (F.map a (S.obj d)).f (C.compL a b (S.obj d) x f) =
      D.compL (F.obj a) (F.obj b) (F.obj (S.obj d))
        ((F.map b (S.obj d)).f x) ((F.map a b).f f) from F.map_comp a b (S.obj d) f x]
    exact (D.compL_assoc _ _ _ _ ((F.map a b).f f) ((F.map b (S.obj d)).f x) (η.η d)).symm
  natural_left a b c g x := by
    change D.compL (F.obj a) (F.obj (S.obj c)) (T.obj (F.obj c)) (η.η c)
      ((F.map a (S.obj c)).f (C.compL a (S.obj b) (S.obj c) ((S.map b c).f g) x)) =
      D.compL (F.obj a) (T.obj (F.obj b)) (T.obj (F.obj c))
        ((T.map (F.obj b) (F.obj c)).f ((F.map b c).f g))
        (D.compL (F.obj a) (F.obj (S.obj b)) (T.obj (F.obj b)) (η.η b) ((F.map a (S.obj b)).f x))
    rw [show (F.map a (S.obj c)).f (C.compL a (S.obj b) (S.obj c) ((S.map b c).f g) x) =
      D.compL (F.obj a) (F.obj (S.obj b)) (F.obj (S.obj c))
        ((F.map (S.obj b) (S.obj c)).f ((S.map b c).f g)) ((F.map a (S.obj b)).f x)
        from F.map_comp a (S.obj b) (S.obj c) x ((S.map b c).f g)]
    exact (D.compL_assoc _ _ _ _ _ _ _).symm.trans
      ((congrArg (fun f => D.compL (F.obj a) (F.obj (S.obj b)) (T.obj (F.obj c))
        f ((F.map a (S.obj b)).f x)) (η.natural b c g)).trans (D.compL_assoc _ _ _ _ _ _ _))

/-- Placement descends through all normalized cyclic faces when supplied with
its strictly natural return comparison (X l.5872–5874, 5894–5898). -/
def equivariantPush :
    Hom (twistedComplex (Bimodule.diagonal C) S) (twistedComplex (Bimodule.diagonal D) T) :=
  pushHom (equivariantCoefficient F S T η)

/-- At length zero the output is the placed arrow followed by the marked
return comparison (F l.265; X l.5888–5892). -/
theorem equivariantPush_insertZero (a : C.Obj) (x : (C.Hom a (S.obj a)).V) :
    (equivariantPush F S T η).f (insertZero ((Bimodule.diagonal C).twist S) a x) =
      insertZero ((Bimodule.diagonal D).twist T) (F.obj a)
        (D.compL (F.obj a) (F.obj (S.obj a)) (T.obj (F.obj a)) (η.η a)
          ((F.map a (S.obj a)).f x)) :=
  pushHom_insertZero (equivariantCoefficient F S T η) a x

end Push


section Product

variable (S : DGFunctor C C) (T : DGFunctor D D)

private abbrev boxCoefficient :=
  ((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist T)

private abbrev productCoefficient :=
  (Bimodule.diagonal (C.tensor D)).twist (S.tensor T)

private theorem boxCoefficient_act (a b c : C.Obj × D.Obj) :
    ((boxCoefficient S T).act a b c).f = ((productCoefficient S T).act a b c).f := by
  refine GComplex.tensor_hom_ext₂ (C.Hom b.1 c.1) (D.Hom b.2 c.2)
    (C.Hom a.1 (S.obj b.1)) (D.Hom a.2 (T.obj b.2))
    fun _ _ _ _ _ _ _ _ g₁ g₂ x₁ x₂ _ hg₂ hx₁ _ => ?_
  change (boxtimesActHom (((Bimodule.diagonal C).twist S).left a.1)
    (((Bimodule.diagonal D).twist T).left a.2) b c).f ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂)) = _
  refine (boxtimesActHom_tmul (((Bimodule.diagonal C).twist S).left a.1)
    (((Bimodule.diagonal D).twist T).left a.2) b c g₁ x₂ hg₂ hx₁).trans ?_
  change _ =
    (tensorCompHom C D a (S.obj b.1, T.obj b.2) (S.obj c.1, T.obj c.2)).f
      ((((S.map b.1 c.1).f g₁) ⊗ₜ[k] ((T.map b.2 c.2).f g₂)) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂))
  exact (tensorCompHom_tmul C D a (S.obj b.1, T.obj b.2) (S.obj c.1, T.obj c.2)
    ((S.map b.1 c.1).f g₁) (g₂ := (T.map b.2 c.2).f g₂) (f₁ := x₁) x₂
    ((T.map b.2 c.2).map_mem_deg hg₂) hx₁).symm

/-- The product twisted coefficient keeps the original two coefficient
factors, with the same Koszul interchange on each exterior action (X l.5872–5874). -/
def boxToProductCoefficient :
    Bimodule.Hom (((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist T))
      ((Bimodule.diagonal (C.tensor D)).twist (S.tensor T)) where
  app a b := Hom.id ((boxCoefficient S T).obj a b)
  natural_right _ _ _ _ _ := rfl
  natural_left a b c g x := LinearMap.congr_fun (boxCoefficient_act S T a b c) (g ⊗ₜ[k] x)

variable (F : DGFunctor (C.tensor D) E) (U : DGFunctor E E)
  (η : (F.compFunctor (S.tensor T)).NatQuasiIso (U.compFunctor F))

/-- The normalized operation of simultaneous collar and interior placement.
Both arrow strings are shuffled before applying the marked comparison
(X l.5872–5874, 5894–5898). -/
def equivariantPlacement :
    Hom ((twistedComplex (Bimodule.diagonal C) S).tensor
      (twistedComplex (Bimodule.diagonal D) T)) (twistedComplex (Bimodule.diagonal E) U) :=
  (equivariantPush F (S.tensor T) U η).comp
    ((mapHom (boxToProductCoefficient S T)).comp
      (shuffle ((Bimodule.diagonal C).twist S) ((Bimodule.diagonal D).twist T)))

/-- At length zero, first place the two arrows and then take the marked
return at their joint placement (F l.265; X l.5888–5892). -/
theorem equivariantPlacement_insertZero (a : C.Obj) (b : D.Obj)
    (x : (C.Hom a (S.obj a)).V) (y : (D.Hom b (T.obj b)).V) :
    (equivariantPlacement S T F U η).f
      (insertZero ((Bimodule.diagonal C).twist S) a x ⊗ₜ[k]
        insertZero ((Bimodule.diagonal D).twist T) b y) =
      insertZero ((Bimodule.diagonal E).twist U) (F.obj (a, b))
        (E.compL (F.obj (a, b)) (F.obj (S.obj a, T.obj b)) (U.obj (F.obj (a, b)))
          (η.η (a, b)) ((F.map (a, b) (S.obj a, T.obj b)).f (x ⊗ₜ[k] y))) := by
  change (equivariantPush F (S.tensor T) U η).f
    ((mapHom (boxToProductCoefficient S T)).f
      ((shuffle ((Bimodule.diagonal C).twist S) ((Bimodule.diagonal D).twist T)).f _)) = _
  rw [shuffle_insertZero, mapHom_insertZero]
  exact equivariantPush_insertZero F (S.tensor T) U η (a, b) (x ⊗ₜ[k] y)

end Product

end ExoticS4.Strict.Trace
