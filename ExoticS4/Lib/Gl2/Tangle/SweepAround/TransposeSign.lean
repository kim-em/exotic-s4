/- Maps whose inverse is the transpose up to signs (MWW Lemma 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutStates
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Nested

/-!
# Transposed inverses with signs

The RII insertion is the transposed removal, up to a sign at each resolution of the bigon. The
inverse of a change of cuts is its transpose. This property extends to every exterior, and the signs
of composites multiply. The mirror image of such an equivalence is the equivalence itself with the
same signs.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool Diagram ReidemeisterDiagram ReidemeisterThree

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- The entries of `g` are the transposed entries of `f`, multiplied by a sign depending on the
resolution in the source of `f`. -/
def TransposeSign {M N : Mat_ (FoamCat P k C)} (f : M ⟶ N) (g : N ⟶ M) (s : M.ι → R) : Prop :=
  ∀ i j σ τ, (g j i).val τ σ = s i * (f i j).val σ τ

namespace TransposeSign
variable {M N K : Mat_ (FoamCat P k C)}

private theorem comp_val (f : M ⟶ N) (g : N ⟶ K) (i : M.ι) (j : K.ι) (σ τ) :
    ((f ≫ g) i j).val σ τ = ∑ l, ∑ ρ, (f i l).val σ ρ * (g l j).val ρ τ := by
  have h := congrFun₂ ((congrArg Subtype.val (Mat_.comp_apply f g i j)).trans
    (map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : (M.X i ⟶ K.X j) →+ Matrix _ _ R) _ _)) σ τ
  rw [h, Matrix.sum_apply]
  rfl

/-- The signs of a composite multiply if the first map preserves the sign of the second. -/
theorem comp {f : M ⟶ N} {f' : N ⟶ M} {g : N ⟶ K} {g' : K ⟶ N} {s t : M.ι → R} {u : N.ι → R}
    (hf : TransposeSign f f' s) (hg : TransposeSign g g' u) (h : Preserves t u f) :
    TransposeSign (f ≫ g) (g' ≫ f') (fun i => s i * t i) := by
  intro i j σ τ
  rw [comp_val, comp_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hf i l σ ρ, hg l j ρ τ]
  by_cases hz : f i l = 0
  · have h₀ : (f i l).val σ ρ = 0 := congrArg (fun a => a.val σ ρ) hz
    rw [h₀]
    ring
  · have e : t i = u l := h i l hz
    change _ = s i * t i * _
    rw [e]
    ring

/-- The inverse of a change of cuts is its transpose. -/
theorem recut {K L : Cx (FoamCat P k C)} (r : CubeRecut K L) :
    TransposeSign r.matrix r.inverse (fun _ => 1) := by
  intro i j σ τ
  rw [one_mul]
  by_cases h : r.vertex i = j
  · subst h
    rw [r.matrix_vertex, r.inverse_vertex]
    obtain ⟨b, h₁, h₂⟩ := (r.term i).isStateBijection
    by_cases hσ : (K.X.X i).web.Adm σ
    · by_cases hτ : (L.X.X (r.vertex i)).web.Adm τ
      · rw [h₁ ⟨σ, hσ⟩ τ, h₂ ⟨τ, hτ⟩ σ]
        have e : (⟨σ, hσ⟩ : {σ // (K.X.X i).web.Adm σ}) = b.symm ⟨τ, hτ⟩ ↔ ⟨τ, hτ⟩ = b ⟨σ, hσ⟩ :=
          b.eq_symm_apply.trans eq_comm
        exact Web.chi_congr (Subtype.ext_iff.symm.trans (e.trans Subtype.ext_iff))
      · exact (not_not.mp fun h => hτ ((r.term i).iso.inv.property.supported _ _ h).1).trans
          (not_not.mp fun h => hτ ((r.term i).iso.hom.property.supported _ _ h).2.1).symm
    · exact (not_not.mp fun h => hσ ((r.term i).iso.inv.property.supported _ _ h).2.1).trans
        (not_not.mp fun h => hσ ((r.term i).iso.hom.property.supported _ _ h).1).symm
  · have h₁ : r.matrix i j = 0 := by simp [CubeRecut.matrix, h]
    have h₂ : r.inverse j i = 0 := by simp [CubeRecut.inverse, Ne.symm h]
    rw [h₁, h₂]
    rfl

/-- The identity is its own transpose. -/
theorem id_val (X : Mat_ (FoamCat P k C)) (i j : X.ι) (σ τ) :
    ((𝟙 X : X ⟶ X) j i).val τ σ = ((𝟙 X : X ⟶ X) i j).val σ τ := by
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self]
    have h : ((X.X i).web.proj : Matrix _ _ R).transpose = (X.X i).web.proj := by
      rw [Web.proj, Matrix.diagonal_transpose]
    exact congrFun₂ h σ τ
  · have h₁ : ((𝟙 X : X ⟶ X) j i).val τ σ = 0 :=
      congrArg (fun a : X.X j ⟶ X.X i => a.val τ σ) (Mat_.id_apply_of_ne X j i (Ne.symm h))
    have h₂ : ((𝟙 X : X ⟶ X) i j).val σ τ = 0 :=
      congrArg (fun a : X.X i ⟶ X.X j => a.val σ τ) (Mat_.id_apply_of_ne X i j h)
    exact h₁.trans h₂.symm

/-- The property extends to every exterior, with the sign of the local resolution. -/
theorem map {X Y : Diagram P k C} {φ : X.complex ⟶ Y.complex} {ψ : Y.complex ⟶ X.complex}
    {s : X.complex.X.ι → R} (h : TransposeSign φ.f ψ.f s) : {D : Type} →
    (H : DiagramContext P k C D) →
    TransposeSign (H.map φ).f (H.map ψ).f (fun i => s (H.localState X i))
  | _, .hole => h
  | _, .left H E => fun i j σ τ =>
    (congrArg₂ (· * ·) (h.map H i.1 j.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl))
      (id_val E.complex.X i.2 j.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr))).trans (mul_assoc _ _ _)
  | _, .right E H => fun i j σ τ =>
    (congrArg₂ (· * ·) (id_val E.complex.X i.1 j.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl))
      (h.map H i.2 j.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr))).trans (mul_left_comm _ _ _)
  | _, .reglue _ H => fun i j σ τ => h.map H i j σ τ
  | _, .close f H => fun i j σ τ => by
    have e₁ : (((DiagramContext.close f H).map φ).f i j).val σ τ =
        Web.chi ((((DiagramContext.close f H).plug X).complex.X.X i).web.Adm σ) *
          ((H.map φ).f i j).val σ τ := Matrix.diagonal_mul _ _ _ _
    have e₂ : (((DiagramContext.close f H).map ψ).f j i).val τ σ =
        Web.chi ((((DiagramContext.close f H).plug Y).complex.X.X j).web.Adm τ) *
          ((H.map ψ).f j i).val τ σ := Matrix.diagonal_mul _ _ _ _
    by_cases hσ : (((DiagramContext.close f H).plug X).complex.X.X i).web.Adm σ
    · by_cases hτ : (((DiagramContext.close f H).plug Y).complex.X.X j).web.Adm τ
      · rw [e₁, e₂, Web.chi_pos hσ, Web.chi_pos hτ, one_mul, one_mul]
        exact h.map H i j σ τ
      · have z₁ := not_not.mp fun h => hτ
          ((((DiagramContext.close f H).map φ).f i j).property.supported σ τ h).2.1
        rw [z₁, e₂, Web.chi_neg hτ, zero_mul, mul_zero]
    · have z₂ := not_not.mp fun h => hσ
        ((((DiagramContext.close f H).map ψ).f j i).property.supported τ σ h).2.1
      rw [z₂, e₁, Web.chi_neg hσ, zero_mul, mul_zero]

/-- The RII equivalence of a bigon has the sign minus one at the two turnbacks. -/
theorem bigon : TransposeSign (bigonEquiv (P := P) (k := k)).hom.f bigonEquiv.inv.f
    FoamCat.RII.Parallel.turnbackSign := fun i _ σ τ =>
  congrFun₂ (FoamCat.RII.Parallel.inclusion_val (P := P) (k := k) i) τ σ

/-- The mirror image of an equivalence is the equivalence with the signs of its transposed inverse,
at matched resolutions. -/
theorem mirror {X Y : Diagram P k C} {e : Cx.HEquiv X.complex Y.complex} {s : X.complex.X.ι → R}
    (h : TransposeSign e.hom.f e.inv.f s) (i : X.complex.X.ι) (j : Y.complex.X.ι) (σ τ) :
    ((mirrorEquiv e).hom.f (X.mirrorMatch.index i) (Y.mirrorMatch.index j)).val σ τ =
      s i * (e.hom.f i j).val (σ ∘ (X.mirrorMatch.web i).arc) (τ ∘ (Y.mirrorMatch.web j).arc) :=
  (mirrorEquiv_match e i j σ τ).trans (h i j _ _)

end TransposeSign
end ExoticS4.Gl2.Tangle.SweepAround
