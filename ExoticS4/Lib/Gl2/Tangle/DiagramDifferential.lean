/- The differential of a diagram in the arcs of its first smoothing (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramSmoothing

/-!
# The differential of a diagram

All resolutions of a diagram have the arcs of its first smoothing. In these arcs the differential
is diagonal on states. Its entry at a crossing is the weight of the saddle, with the Koszul sign of
the preceding tensor factors.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Diagram
open Equiv CategoryTheory
open scoped Web

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The arcs of a resolution are the arcs of the first smoothing. -/
def arcs {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    (D.complex.X.X i).E ≃ D.smoothing.E
  | .flat X, _ => Equiv.refl X.E
  | .positive X _ _ _, i => match i with | false => Equiv.refl X.E | true => Equiv.refl X.E
  | .negative X _ _ _, i => match i with | false => Equiv.refl X.E | true => Equiv.refl X.E
  | .tensor D E, i => sumCongr (D.arcs i.1) (E.arcs i.2)
  | .reglue _ D, i => D.arcs i
  | .close _ D, i => D.arcs i

/-- The weight of the saddle at two arcs. -/
def saddleWeight {E : Type} (P : Pigments R) (a b : E) (σ : E → Bool) : R :=
  Web.chi (σ a = σ b) * (P.r (σ a) : R)

/-- The diagonal entries of the differential between two resolutions. -/
def weight {C : Type} : (D : Diagram P k C) → (i j : D.complex.X.ι) → (D.smoothing.E → Bool) → R
  | .flat _, _, _, _ => 0
  | .positive _ a b _, i, j, σ => match i, j with
    | false, true => saddleWeight P a b σ
    | _, _ => 0
  | .negative _ a b _, i, j, σ => match i, j with
    | false, true => saddleWeight P a b σ
    | _, _ => 0
  | .tensor D E, i, j, σ =>
      Web.chi (i.2 = j.2) * D.weight i.1 j.1 (σ ∘ Sum.inl) +
        Web.chi (i.1 = j.1) * ((((D.complex.deg i.1).negOnePow : ℤ) : R) *
          E.weight i.2 j.2 (σ ∘ Sum.inr))
  | .reglue _ D, i, j, σ => D.weight i j σ
  | .close _ D, i, j, σ => D.weight i j σ

omit [Invertible (2 : R)] in
private theorem saddle_entry {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (a b : E)
    (σ τ : E → Bool) (h : W.Adm σ) :
    W.saddleMat P a b σ τ = Web.chi (σ = τ) * saddleWeight P a b σ := by
  rw [Web.saddleMat, Matrix.diagonal_apply]
  by_cases hστ : σ = τ
  · rw [ite_eq_left hστ, Web.chi_pos hστ, one_mul, saddleWeight]
    exact congrArg (· * _) (Web.chi_congr (and_iff_right h))
  · rw [ite_eq_right hστ, Web.chi_neg hστ, zero_mul]

private theorem id_entry {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι)
    (σ : (D.complex.X.X i).E → Bool) (τ : (D.complex.X.X j).E → Bool)
    (h : (D.complex.X.X i).web.Adm σ) :
    ((𝟙 D.complex.X : D.complex.X ⟶ D.complex.X) i j).val σ τ =
      Web.chi (i = j ∧ σ ∘ (D.arcs i).symm = τ ∘ (D.arcs j).symm) := by
  by_cases hij : i = j
  · subst hij
    rw [Mat_.id_apply_self]
    change (D.complex.X.X i).web.proj σ τ = _
    rw [Web.proj, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ
      rw [ite_eq_left rfl, Web.chi_pos h, Web.chi_pos ⟨rfl, rfl⟩]
    · rw [ite_eq_right hστ, Web.chi_neg fun h' => hστ
        ((D.arcs i).symm.surjective.injective_comp_right h'.2)]
  · rw [Mat_.id_apply_of_ne _ _ _ hij, Web.chi_neg fun h' => hij h'.1]
    rfl

private theorem sgn_entry {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι)
    (σ : (D.complex.X.X i).E → Bool) (τ : (D.complex.X.X j).E → Bool) :
    (D.complex.sgn i j).val σ τ = (((D.complex.deg i).negOnePow : ℤ) : R) *
      ((𝟙 D.complex.X : D.complex.X ⟶ D.complex.X) i j).val σ τ := by
  rcases Int.even_or_odd (D.complex.deg i) with h | h
  · simp [Cx.sgn, Int.negOnePow_even _ h]
  · simp [Cx.sgn, Int.negOnePow_odd _ h]

private theorem tensor_entry {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (i j : D.complex.X.ι) (i' j' : E.complex.X.ι)
    (σ : (D.complex.X.X i).E ⊕ (E.complex.X.X i').E → Bool)
    (τ : (D.complex.X.X j).E ⊕ (E.complex.X.X j').E → Bool) :
    ((D.tensor E).complex.d (i, i') (j, j')).val σ τ =
      (D.complex.d i j).val (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        ((𝟙 E.complex.X : E.complex.X ⟶ E.complex.X) i' j').val (σ ∘ Sum.inr) (τ ∘ Sum.inr) +
      (D.complex.sgn i j).val (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        (E.complex.d i' j').val (σ ∘ Sum.inr) (τ ∘ Sum.inr) := rfl

omit [Invertible (2 : R)] in
private theorem chi_sum {E F E' F' G H : Type} (a : E ≃ G) (b : E' ≃ G) (c : F ≃ H) (d : F' ≃ H)
    (σ : E ⊕ F → Bool) (τ : E' ⊕ F' → Bool) :
    (Web.chi (σ ∘ (sumCongr a c).symm = τ ∘ (sumCongr b d).symm) : R) =
      Web.chi ((σ ∘ Sum.inl) ∘ a.symm = (τ ∘ Sum.inl) ∘ b.symm) *
        Web.chi ((σ ∘ Sum.inr) ∘ c.symm = (τ ∘ Sum.inr) ∘ d.symm) := by
  rw [Web.chi_mul_chi]
  refine Web.chi_congr ⟨fun h => ⟨funext fun x => congrFun h (.inl x),
    funext fun x => congrFun h (.inr x)⟩, fun h => funext fun x => ?_⟩
  rcases x with x | x
  · exact congrFun h.1 x
  · exact congrFun h.2 x

/-- In the arcs of the first smoothing the differential is diagonal, with the given weights. -/
theorem d_entry {C : Type} : (D : Diagram P k C) → (i j : D.complex.X.ι) →
    (σ : (D.complex.X.X i).E → Bool) → (τ : (D.complex.X.X j).E → Bool) →
    (D.complex.X.X i).web.Adm σ →
    (D.complex.d i j).val σ τ =
      Web.chi (σ ∘ (D.arcs i).symm = τ ∘ (D.arcs j).symm) *
        D.weight i j (σ ∘ (D.arcs i).symm)
  | .flat _, _, _, _, _, _ => (mul_zero _).symm
  | .positive X a b _, i, j, σ, τ, h => match i, j, σ, τ, h with
    | false, true, σ, τ, h => saddle_entry X.web a b σ τ h
    | false, false, _, _, _ => (mul_zero _).symm
    | true, true, _, _, _ => (mul_zero _).symm
    | true, false, _, _, _ => (mul_zero _).symm
  | .negative X a b _, i, j, σ, τ, h => match i, j, σ, τ, h with
    | false, true, σ, τ, h => saddle_entry X.web a b σ τ h
    | false, false, _, _, _ => (mul_zero _).symm
    | true, true, _, _, _ => (mul_zero _).symm
    | true, false, _, _, _ => (mul_zero _).symm
  | .tensor D E, p, q, σ, τ, h => by
    obtain ⟨i, i'⟩ := p
    obtain ⟨j, j'⟩ := q
    obtain ⟨h₁, h₂⟩ := Web.tensor_adm.mp h
    refine (tensor_entry D E i j i' j' σ τ).trans ?_
    rw [D.d_entry i j _ _ h₁, E.d_entry i' j' _ _ h₂, sgn_entry, id_entry D i j _ _ h₁,
      id_entry E i' j' _ _ h₂, ← Web.chi_mul_chi, ← Web.chi_mul_chi]
    refine Eq.trans ?_ (congrArg (· * _)
      (chi_sum (D.arcs i) (D.arcs j) (E.arcs i') (E.arcs j') σ τ)).symm
    change _ = _ * (Web.chi (i' = j') * D.weight i j ((σ ∘ Sum.inl) ∘ (D.arcs i).symm) +
      Web.chi (i = j) * ((((D.complex.deg i).negOnePow : ℤ) : R) *
        E.weight i' j' ((σ ∘ Sum.inr) ∘ (E.arcs i').symm)))
    ring
  | .reglue θ D, i, j, σ, τ, h => D.d_entry i j σ τ ((Web.reglue_adm _).mp h)
  | .close f D, i, j, σ, τ, h => by
    have h' := D.d_entry i j σ τ ((Web.reindex_adm _).mp h).1
    refine Eq.trans ?_ h'
    change (((D.complex.X.X i).web.reindex f).proj ⬝ (D.complex.d i j).val) σ τ = _
    rw [Web.proj, Matrix.diagonal_mul]
    exact (congrArg (· * _) (Web.chi_pos h)).trans (one_mul _)

end ExoticS4.Gl2.Tangle.Diagram
