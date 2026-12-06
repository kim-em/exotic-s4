/- Coefficient ingredients for Carter–Saito MM9 (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoRelations

/-!
# MM9: surviving R2 coefficients

Bar-Natan Section 8.3, Figure 12 compares a one-crossing diagram with the circular
clip obtained by inserting an R2 pair and removing a different overlapping pair.
The middle diagram has three crossings. These are direct coefficient computations
on the actual local R2 event maps needed in that clip; they do not use an inverse
round trip or agreement with the ETW maps.

These local entries are used by the placed comparison in `MM9Clip.lean`. The
circle corrections carry opposite signs before the middle Koszul transposition.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM9

open CategoryTheory
open FoamCat

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The actual antiparallel insertion has coefficient +1 on its surviving state,
for every boundary colouring, including both distinct-pigment choices. -/
theorem antiparallel_insert_coefficient (σ : Bool → Bool) :
    movieCoefficient () (false, true) σ (RII.expandC σ)
      (RII.antiparallelInclusion (P := P) (k := k)) = 1 := by
  simpa only [movieCoefficient, RII.antiparallelInclusion, Web.chi, ite_true] using
    (RII.isoC_hom_apply (P := P) (k := k) σ (RII.expandC σ))

/-- The actual antiparallel removal has the same nonzero surviving coefficient. -/
theorem antiparallel_remove_coefficient (σ : Bool → Bool) :
    movieCoefficient (false, true) () (RII.expandC σ) σ
      (RII.antiparallelProjection (P := P) (k := k)) = 1 := by
  simpa only [movieCoefficient, RII.antiparallelProjection, Web.chi, ite_true] using
    (RII.isoC_inv_apply (P := P) (k := k) (RII.expandC σ) σ)

/-- Changing the parallel survivor's web presentation introduces no scalar. -/
theorem parallel_survivor_hom_val :
    (RII.Parallel.survivorIso (P := P) (k := k)).hom.val = RII.isoC.hom.val := by
  simp only [RII.Parallel.survivorIso, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    comp_val, RII.normV, RII.webIso_inv_val]
  exact (RII.isoC (P := P) (k := k)).hom.property.supported.mul_proj

/-- The inverse presentation comparison likewise preserves the surviving matrix. -/
theorem parallel_survivor_inv_val :
    (RII.Parallel.survivorIso (P := P) (k := k)).inv.val = RII.isoC.inv.val := by
  simp only [RII.Parallel.survivorIso, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    comp_val, RII.normV, RII.webIso_hom_val]
  exact (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
    W.proj * (RII.isoC (P := P) (k := k)).inv.val) (RII.par_webV (P := P) (k := k))).trans
    (RII.isoC (P := P) (k := k)).inv.property.supported.proj_mul

/-- Parallel R2 insertion has coefficient +1 without using the inverse-pair test. -/
theorem parallel_insert_coefficient (σ : Bool → Bool) :
    movieCoefficient () (true, false) σ (RII.expandC σ)
      (RII.Parallel.inclusion (P := P) (k := k)) = 1 := by
  simpa only [movieCoefficient, RII.Parallel.inclusion, parallel_survivor_hom_val,
    Web.chi, ite_true] using (RII.isoC_hom_apply (P := P) (k := k) σ (RII.expandC σ))

/-- Parallel R2 removal has the same coefficient on the explicitly extended state. -/
theorem parallel_remove_coefficient (σ : Bool → Bool) :
    movieCoefficient (true, false) () (RII.expandC σ) σ
      (RII.Parallel.projection (P := P) (k := k)) = 1 := by
  simpa only [movieCoefficient, RII.Parallel.projection, parallel_survivor_inv_val,
    Web.chi, ite_true] using (RII.isoC_inv_apply (P := P) (k := k) (RII.expandC σ) σ)

/-- Distinct boundary pigments kill the saddle leaving the antiparallel survivor.
This is a colour-level zero row, not an assertion that the differential is zero. -/
theorem antiparallel_exit_row_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    (RII.edgeD (P := P) (k := k)).val (RII.expandC σ) τ = 0 := by
  simp [RII.edgeD_val, Matrix.diagonal_apply, RII.expandC, Web.chi, Ne.symm hσ]

/-- The differential entering that state also vanishes on distinct pigments. -/
theorem antiparallel_entry_column_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    (RII.edgeB (P := P) (k := k)).val τ (RII.expandC σ) = 0 := by
  by_cases hτ : τ = RII.expandC σ <;>
    simp [RII.edgeB_val, hτ, RII.expandC, Web.chi, hσ]

/-- The outgoing parallel saddle is the transposed antiparallel entering saddle. -/
theorem parallel_exit_row_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    (RII.edgePD (P := P) (k := k)).val (RII.expandC σ) τ = 0 := by
  simpa only [RII.edgePD_val, Matrix.neg_apply, Matrix.transpose_apply, neg_eq_zero] using
    (antiparallel_entry_column_zero (P := P) (k := k) σ hσ τ)

/-- The parallel entering column vanishes at the same distinct-pigment state. -/
theorem parallel_entry_column_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    (RII.edgePB (P := P) (k := k)).val τ (RII.expandC σ) = 0 := by
  simpa only [RII.edgePB_val, Matrix.transpose_apply] using
    (antiparallel_exit_row_zero (P := P) (k := k) σ hσ τ)

private def entryHom {C : Type} {X Y : FoamCat P k C}
    (σ : X.E → Bool) (τ : Y.E → Bool) : (X ⟶ Y) →+ R where
  toFun f := f.val σ τ
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A selected matrix coefficient descends to homotopy if its source row and
its target column kill the differentials. These are colour-level conditions. -/
private theorem coefficient_homotopic_of_zero_row_column {C : Type}
    {K L : Cx (FoamCat P k C)} {φ ψ : K ⟶ L} (h : Cx.Homotopic φ ψ)
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t (υ : (K.X.X t).E → Bool), (K.d i t).val σ υ = 0)
    (hL : ∀ t (υ : (L.X.X t).E → Bool), (L.d t j).val υ τ = 0) :
    movieCoefficient i j σ τ φ = movieCoefficient i j σ τ ψ := by
  simpa only [Mat_.add_apply, Mat_.comp_apply, map_add, map_sum, entryHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, comp_val, Matrix.mul_apply, hK, hL,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, movieCoefficient] using
    congrArg (entryHom σ τ) (congrFun (congrFun h.some.eq i) j)

private theorem antiparallel_outgoing_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (t : Bool × Bool) (υ : ((RII.antiCx (P := P) (k := k)).X.X t).E → Bool) :
    ((RII.antiCx (P := P) (k := k)).d (false, true) t).val (RII.expandC σ) υ = 0 := by
  rcases t with ⟨(_ | _), (_ | _)⟩ <;> first
    | exact antiparallel_exit_row_zero σ hσ υ
    | exact congrArg (fun f => f.val (RII.expandC σ) υ)
        (RII.d_from_middle_zero (P := P) (k := k) _ _ (Or.inr rfl) (by decide))

private theorem antiparallel_incoming_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (t : Bool × Bool) (υ : ((RII.antiCx (P := P) (k := k)).X.X t).E → Bool) :
    ((RII.antiCx (P := P) (k := k)).d t (false, true)).val υ (RII.expandC σ) = 0 := by
  by_cases ht : t = (false, false)
  · subst t
    exact antiparallel_entry_column_zero σ hσ υ
  · exact congrArg (fun f => f.val υ (RII.expandC σ))
      (RII.d_to_middle_zero (P := P) (k := k) t _ ht (Or.inr rfl))

private theorem parallel_outgoing_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (t : Bool × Bool) (υ : ((RII.parallelCx (P := P) (k := k)).X.X t).E → Bool) :
    ((RII.parallelCx (P := P) (k := k)).d (true, false) t).val (RII.expandC σ) υ = 0 := by
  rcases t with ⟨(_ | _), (_ | _)⟩ <;> first
    | exact parallel_exit_row_zero σ hσ υ
    | exact congrArg (fun f => f.val (RII.expandC σ) υ)
        (RII.Parallel.d_from_middle_zero (P := P) (k := k) _ _ (Or.inl rfl) (by decide))

private theorem parallel_incoming_zero (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (t : Bool × Bool) (υ : ((RII.parallelCx (P := P) (k := k)).X.X t).E → Bool) :
    ((RII.parallelCx (P := P) (k := k)).d t (true, false)).val υ (RII.expandC σ) = 0 := by
  by_cases ht : t = (false, false)
  · subst t
    exact parallel_entry_column_zero σ hσ υ
  · exact congrArg (fun f => f.val υ (RII.expandC σ))
      (RII.Parallel.d_to_middle_zero (P := P) (k := k) t _ ht (Or.inl rfl))

/-- The distinct-pigment insertion coefficient is invariant under genuine chain homotopy. -/
theorem antiparallel_insert_coefficient_homotopic
    {φ ψ : Cx.single (swapArcs (P := P) (k := k)) 0 ⟶ RII.antiCx}
    (h : Cx.Homotopic φ ψ) (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    movieCoefficient () (false, true) σ (RII.expandC σ) φ =
      movieCoefficient () (false, true) σ (RII.expandC σ) ψ :=
  coefficient_homotopic_of_zero_row_column h () (false, true) σ (RII.expandC σ)
    (fun _ _ => rfl) (antiparallel_incoming_zero σ hσ)

/-- The corresponding removal coefficient also descends to homotopy. -/
theorem antiparallel_remove_coefficient_homotopic
    {φ ψ : RII.antiCx ⟶ Cx.single (swapArcs (P := P) (k := k)) 0}
    (h : Cx.Homotopic φ ψ) (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    movieCoefficient (false, true) () (RII.expandC σ) σ φ =
      movieCoefficient (false, true) () (RII.expandC σ) σ ψ :=
  coefficient_homotopic_of_zero_row_column h (false, true) () (RII.expandC σ) σ
    (antiparallel_outgoing_zero σ hσ) (fun _ _ => rfl)

/-- Parallel insertion uses the same homotopy-invariant distinct-pigment test. -/
theorem parallel_insert_coefficient_homotopic
    {φ ψ : Cx.single (swapArcs (P := P) (k := k)) 0 ⟶ RII.parallelCx}
    (h : Cx.Homotopic φ ψ) (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    movieCoefficient () (true, false) σ (RII.expandC σ) φ =
      movieCoefficient () (true, false) σ (RII.expandC σ) ψ :=
  coefficient_homotopic_of_zero_row_column h () (true, false) σ (RII.expandC σ)
    (fun _ _ => rfl) (parallel_incoming_zero σ hσ)

/-- Parallel removal has the homotopy-invariant coefficient +1 as well. -/
theorem parallel_remove_coefficient_homotopic
    {φ ψ : RII.parallelCx ⟶ Cx.single (swapArcs (P := P) (k := k)) 0}
    (h : Cx.Homotopic φ ψ) (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    movieCoefficient (true, false) () (RII.expandC σ) σ φ =
      movieCoefficient (true, false) () (RII.expandC σ) σ ψ :=
  coefficient_homotopic_of_zero_row_column h (true, false) () (RII.expandC σ) σ
    (parallel_outgoing_zero σ hσ) (fun _ _ => rfl)

/-- At the circle vertex of the actual parallel inclusion both retained colors
must agree. The freely chosen circle color contributes the indicated unit. -/
theorem parallel_circle_insert_entry (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    ((RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ =
      -(Web.chi ((Web.bigonResolution true false).Adm τ ∧
        RII.boundary τ = σ ∧ σ false = σ true) *
        (P.r (σ false) : R) * (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R)) := by
  simp only [RII.Parallel.inclusion, comp_val, neg_val, parallel_survivor_hom_val,
    Matrix.mul_neg, Matrix.neg_apply, neg_inj, RII.edgePD_val, RII.edgeB_val,
    Matrix.transpose_neg, neg_neg, Matrix.diagonal_transpose,
    RII.gammaActual_val]
  rw [Matrix.mul_apply, Finset.sum_eq_single (RII.expandC σ)]
  · simp only [RII.isoC_hom_apply, Matrix.diagonal_mul, Matrix.transpose_apply]
    rw [RII.beta_apply]
    by_cases hσ : σ false = σ true
    · simp [Web.bigonResolution_adm, RII.expandC, RII.expandA, funext_iff, Sum.forall,
        Web.chi, hσ, ← ite_and, and_comm, eq_comm]
    · simp [RII.expandC, Web.chi, hσ]
  · intro a _ ha
    simp [RII.isoC_hom_apply, Web.chi, ha]
  · simp

/-- At the circle vertex of the actual parallel projection the cap has the
opposite overall sign to the inclusion, with the same support and units. -/
theorem parallel_circle_remove_entry (τ : Bool ⊕ Bool → Bool) (σ : Bool → Bool) :
    ((RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ =
      Web.chi ((Web.bigonResolution true false).Adm τ ∧
        RII.boundary τ = σ ∧ σ false = σ true) *
        (P.r (σ false) : R) * (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R) := by
  simp only [RII.Parallel.projection, comp_val, neg_val, parallel_survivor_inv_val,
    RII.betaActual_val, RII.edgePB_val, RII.edgeD_val,
    Matrix.neg_mul, neg_neg, Matrix.diagonal_transpose]
  rw [Matrix.mul_apply, Finset.sum_eq_single (RII.expandC σ)]
  · simp only [RII.isoC_inv_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [RII.gamma_apply]
    by_cases hσ : σ false = σ true
    · simp [Web.bigonResolution_adm, RII.expandC, RII.boundary, funext_iff,
        Bool.forall_bool, Web.chi, hσ, mul_comm, ← ite_and]
    · simp [RII.expandC, Web.chi, hσ, Ne.symm hσ]
  · intro a _ ha
    simp [RII.isoC_inv_apply, Web.chi, ha]
  · simp

end ExoticS4.Gl2.Tangle.MovieMove.MM9
