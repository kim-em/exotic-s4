/-
The first two signed residuals of the shifted bar (F l.1334–1354; spike T2).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarHigher
public import ExoticS4.Lib.Strict.Hochschild

/-! # Signs in the end and shifted bar -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open DGCat

variable {k : Type} [CommRing k]

namespace Strict.Coeff

variable {C : LinCat k} (M : Coeff C)

/-- In arity two the end takes the pasted terms with positive signs and the
composite term with a negative sign (F l.1334–1340). -/
theorem delta_one_apply (u : M.Col 1) {a b c : C.Obj}
    (f : C.Hom a b) (g : C.Hom b c) :
    M.δ 1 u a b f c g =
      M.r c f (u b c g) - (show (M.B a).X c from u a c (comp₂ C a b c g f)) +
        M.l a g (u a b f) := by
  change (M.δ0 1 u a b f + M.δ1 1 u a b f) c g = _
  rw [M.δ0_apply, M.δ1_apply]
  change (Fam.cofreeMap (M.rho f) b (u b) + Fam.next (M.D0 a) a (u a) b f) c g = _
  simp only [Fam.cofree_add_apply, Fam.cofreeMap_apply, Fam.next_apply, Fam.cofree_neg_apply,
    Fam.pre_apply, D0_apply, rho, LinearMap.add_apply, LinearMap.neg_apply]
  simp only [neg_add, neg_neg, sub_eq_add_neg, add_assoc]
  rfl

end Strict.Coeff

namespace DGCat.BarHigher

variable {C : DGCat k} {L L' : C.LeftModule}

/-- The endpoint obstruction for the next arity. The bar face on the input includes
the internal merges and the input action, and the sole output face is the output
action. Its commutator primitive is the next operation (F l.1334–1340). -/
def endpointResidual (T : Operations L L') (n : ℕ) (c : C.Obj) :
    (barT L (n + 1) c).V →ₗ[k] (L'.obj c).V :=
  T n c ∘ₗ barFace L n c - barFaceZero L' c ∘ₗ entry T (n + 1) 1 c

/-- The arity-two endpoint residual is composite minus paste for even arrows.
Thus the tower equation with column sign +1 uses the same degree −2 primitive as
the shifted bar equation (F l.1334–1340; spike T2). -/
theorem endpointResidual_pair (T : Operations L L') {a b c : C.Obj}
    (f : (C.Hom a b).V) (g : (C.Hom b c).V) (hg : (C.Hom b c).sgn g = g)
    (x : (L.obj a).V) :
    endpointResidual T 1 c
        (barGen C (barT L 1) c b g (barGen C (barT L 0) b a f x)) =
      T 1 c (barGen C (barT L 0) c a (C.compL a b c g f) x) -
        T 1 c (barGen C (barT L 0) c b g (L.actL a b f x)) -
        L'.actL b c g (T 1 b (barGen C (barT L 0) b a f x)) := by
  change T 1 c (barFaceStep C L.obj (barFaceZero L) c
    (barGen C (barStep C L.obj) c b g (barGen C L.obj b a f x))) -
    barFaceZero L' c (entry T 2 1 c
      (barGen C (barT L 1) c b g (barGen C (barT L 0) b a f x))) = _
  rw [barFaceStep_gen, barMulL_gen, hg, barFaceZero_gen]
  have he := entry_gen T 1 0 c b g (barGen C (barT L 0) b a f x)
  rw [he, entry_zero]
  exact congrArg₂ (· - ·) (map_sub (T 1 c) _ _) (barFaceZero_gen L' c b g _)

end DGCat.BarHigher
end ExoticS4
