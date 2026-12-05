/-
Explicit antiparallel Reidemeister II chain maps (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoFoams
public import ExoticS4.Lib.Gl2.Tangle.Morse
/-!
# Actual antiparallel RII maps

The circle component of the projection is minus cap-then-edge; the matching component
is the subdivision cylinder. The inclusion uses the corresponding signed cup correction.
Only the two split saddle identities from `TwoFoams` are needed to prove these are chain
maps. The middle-vertex identity needed for a full contraction remains separate.
No witness is chosen from `reidemeisterTwo_antiparallel`.

These are the shaded framed maps. Their comparison with the ETW simple-resolution
normalization, the parallel case and geometric realization remain obligations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Homological degrees of the two-crossing cube, independent of its foam parameters. -/
def cubeDegree (p : Bool × Bool) : ℤ :=
  (bif p.1 then 0 else -1) + (bif p.2 then 1 else 0)

/-- No differential enters a middle vertex except from the first vertex. -/
theorem d_to_middle_zero (p q : Bool × Bool) (hp : p ≠ (false, false))
    (hq : q = (true, false) ∨ q = (false, true)) :
    (antiCx (P := P) (k := k)).d p q = 0 :=
  Classical.byContradiction fun h =>
    (show ∀ p q : Bool × Bool, p ≠ (false, false) →
      (q = (true, false) ∨ q = (false, true)) →
      cubeDegree q ≠ cubeDegree p + 1 from by decide) p q hp hq
        (antiCx.d_deg p q h)

/-- No differential leaves a middle vertex except toward the final vertex. -/
theorem d_from_middle_zero (p q : Bool × Bool)
    (hp : p = (true, false) ∨ p = (false, true)) (hq : q ≠ (true, true)) :
    (antiCx (P := P) (k := k)).d p q = 0 :=
  Classical.byContradiction fun h =>
    (show ∀ p q : Bool × Bool, (p = (true, false) ∨ p = (false, true)) →
      q ≠ (true, true) → cubeDegree q ≠ cubeDegree p + 1 from by decide)
        p q hp hq (antiCx.d_deg p q h)

/-- Explicit RII projection: identity on the surviving vertex, minus cap-then-edge on the circle. -/
def antiparallelProjection : (antiCx (P := P) (k := k)) ⟶ Cx.single swapArcs 0 where
  f := fun p _ => match p with
    | (false, true) => isoC.inv
    | (true, false) => -(beta ≫ edgeB) ≫ isoC.inv
    | _ => 0
  deg := by
    rintro ⟨(_ | _), (_ | _)⟩ _ h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single (swapArcs (P := P) (k := k)) 0).d = 0 from rfl,
      Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (_ : Unit) => ?_
    change (∑ q : Bool × Bool, antiCx.d p q ≫
      (show antiCx.X.X q ⟶ (swapArcs (P := P) (k := k)) from match q with
        | (false, true) => isoC.inv
        | (true, false) => -(beta ≫ edgeB) ≫ isoC.inv
        | _ => 0)) = 0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Limits.comp_zero, add_zero, zero_add]
    by_cases hp : p = (false, false)
    · subst p
      change edgeA ≫ (-(beta ≫ edgeB) ≫ isoC.inv) + edgeB ≫ isoC.inv = 0
      simp only [← Category.assoc, Preadditive.comp_neg,
        edgeA_beta, Category.id_comp, neg_add_cancel]
    · rw [d_to_middle_zero p _ hp (Or.inl rfl), d_to_middle_zero p _ hp (Or.inr rfl),
        Limits.zero_comp, Limits.zero_comp, zero_add]
/-- Explicit RII inclusion: the surviving vertex and its signed cup correction. -/
def antiparallelInclusion : Cx.single (swapArcs (P := P) (k := k)) 0 ⟶ antiCx where
  f := fun _ p => match p with
    | (false, true) => isoC.hom
    | (true, false) => isoC.hom ≫ (-(edgeD ≫ gamma))
    | _ => 0
  deg := by
    rintro _ ⟨(_ | _), (_ | _)⟩ h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single (swapArcs (P := P) (k := k)) 0).d = 0 from rfl,
      Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (q : Bool × Bool) => ?_
    change (0 : (swapArcs (P := P) (k := k)) ⟶ antiCx.X.X q) =
      ∑ p : Bool × Bool, (show swapArcs ⟶ antiCx.X.X p from match p with
        | (false, true) => isoC.hom
        | (true, false) => isoC.hom ≫ (-(edgeD ≫ gamma))
        | _ => 0) ≫ antiCx.d p q
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Limits.zero_comp, add_zero, zero_add]
    by_cases hq : q = (true, true)
    · subst q
      change 0 = (isoC.hom ≫ (-(edgeD ≫ gamma))) ≫ edgeC + isoC.hom ≫ edgeD
      simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg,
        gamma_edgeC, Category.comp_id, neg_add_cancel]
    · rw [d_from_middle_zero _ q (Or.inl rfl) hq,
        d_from_middle_zero _ q (Or.inr rfl) hq, Limits.comp_zero, Limits.comp_zero, zero_add]
/-- The cup-cap sphere relation gives exact cancellation on the surviving matching. -/
theorem antiparallelInclusion_projection :
    antiparallelInclusion (P := P) (k := k) ≫ antiparallelProjection =
      𝟙 (Cx.single swapArcs 0) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
  cases a; cases b
  rw [Cx.id_f, Mat_.id_apply_self]
  change (∑ p : Bool × Bool,
    (show (swapArcs (P := P) (k := k)) ⟶ antiCx.X.X p from match p with
      | (false, true) => isoC.hom
      | (true, false) => isoC.hom ≫ (-(edgeD ≫ gamma))
      | _ => 0) ≫
    (show antiCx.X.X p ⟶ swapArcs from match p with
      | (false, true) => isoC.inv
      | (true, false) => -(beta ≫ edgeB) ≫ isoC.inv
      | _ => 0)) = 𝟙 _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Limits.zero_comp, add_zero, zero_add,
    Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
  rw [← Category.assoc gamma beta (edgeB ≫ isoC.inv), gamma_beta]
  simp only [Limits.zero_comp, Limits.comp_zero, zero_add, Iso.hom_inv_id]

end ExoticS4.Gl2.Tangle.FoamCat.RII
