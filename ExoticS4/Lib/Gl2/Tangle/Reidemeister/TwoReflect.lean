/-
The antiparallel RII removal under the exchange of the two crossings (MWW lines 709–739).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoRelations
/-!
# Exchanging the crossings of the antiparallel bigon

Exchanging the arcs of the two crossings of the antiparallel bigon, together with the two
strands, fixes every entry of the explicit RII projection. This is the local step in comparing
the removals at the bottom of the front and back sweeps (MWW Lemma 3.11, lines 709–739,
PI-001c).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The exchange fixes the entry at the surviving resolution. -/
theorem isoC_inv_reflect (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (isoC (P := P) (k := k)).inv.val (σ ∘ Sum.swap) (τ ∘ not) =
      (isoC (P := P) (k := k)).inv.val σ τ := by
  rw [isoC_inv_apply, isoC_inv_apply]
  apply Web.chi_congr
  constructor <;> intro h <;> funext x <;> rcases x with (_ | _) | (_ | _)
  all_goals first
    | simpa [expandC] using congrFun h (.inl false) | simpa [expandC] using congrFun h (.inl true)
    | simpa [expandC] using congrFun h (.inr false) | simpa [expandC] using congrFun h (.inr true)

/-- The entry of the projection at the circle resolution. -/
theorem circleEntry_apply (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (-(beta ≫ edgeB) ≫ (isoC (P := P) (k := k)).inv).val σ τ =
      (beta (P := P) (k := k)).val σ (expandC τ) *
        (Web.chi ((Web.bigonResolution false false).Adm (expandC τ) ∧
          expandC τ (.inr false) = expandC τ (.inr true)) *
          (P.r (expandC τ (.inr false)) : R)) := by
  have hv : (-(beta ≫ edgeB) ≫ (isoC (P := P) (k := k)).inv).val =
      -((beta (P := P) (k := k)).val ⬝ (edgeB (P := P) (k := k)).val ⬝
        (isoC (P := P) (k := k)).inv.val) := rfl
  rw [hv, Matrix.neg_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib,
    Finset.sum_eq_single (expandC τ)]
  · rw [isoC_inv_apply, Web.chi_pos rfl, mul_one, edgeB_val, Matrix.mul_neg, Matrix.neg_apply,
      neg_neg, Matrix.mul_diagonal]
  · intro ν _ hν
    rw [isoC_inv_apply, Web.chi_neg hν, mul_zero, neg_zero]
  · simp

/-- The exchange fixes the entry at the circle resolution. -/
theorem circleEntry_reflect (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (-(beta ≫ edgeB) ≫ (isoC (P := P) (k := k)).inv).val (σ ∘ Sum.swap) (τ ∘ not) =
      (-(beta ≫ edgeB) ≫ (isoC (P := P) (k := k)).inv).val σ τ := by
  rw [circleEntry_apply, circleEntry_apply, beta_apply, beta_apply]
  simp only [Web.bigonResolution_adm, funext_iff, Sum.forall, Bool.forall_bool, expandC, expandA,
    boundary, Function.comp_apply, Sum.swap_inl, Sum.swap_inr, Bool.not_false, Bool.not_true]
  cases σ (.inl false) <;> cases σ (.inl true) <;> cases σ (.inr false) <;>
    cases σ (.inr true) <;> cases τ false <;> cases τ true <;> simp [Web.chi]

end ExoticS4.Gl2.Tangle.FoamCat.RII
