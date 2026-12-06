/-
Explicit parallel Reidemeister II chain maps (paper F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoParallel
public import ExoticS4.Lib.Gl2.Tangle.Morse

/-!
# Actual parallel RII maps

The circle correction uses the signed cap and cup of `TwoParallel` and the
actual tensor differential. The surviving matching component is the explicit
subdivision cylinder. No map is chosen from an admitted RII equivalence.
The named maps agree with the full contraction's selected maps. Comparison with
ETW's simple-resolution normalization remains a separate obligation.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII.Parallel
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The subdivision cylinder from the matching to the actual surviving parallel vertex. -/
def survivorIso : exchanged (P := P) (k := k) 0 ≅ parallelCx.X.X (true, false) :=
  (normV ≪≫ isoC.symm).symm

/-- Homological degrees of the two-crossing cube, independent of its foam parameters. -/
def cubeDegree (p : Bool × Bool) : ℤ :=
  (bif p.1 then 0 else -1) + (bif p.2 then 1 else 0)

/-- No differential enters a middle vertex except from the first vertex. -/
theorem d_to_middle_zero (p q : Bool × Bool) (hp : p ≠ (false, false))
    (hq : q = (true, false) ∨ q = (false, true)) :
    (parallelCx (P := P) (k := k)).d p q = 0 :=
  Classical.byContradiction fun h =>
    (show ∀ p q : Bool × Bool, p ≠ (false, false) →
      (q = (true, false) ∨ q = (false, true)) →
      cubeDegree q ≠ cubeDegree p + 1 from by decide) p q hp hq
        (parallelCx.d_deg p q h)

/-- No differential leaves a middle vertex except toward the final vertex. -/
theorem d_from_middle_zero (p q : Bool × Bool)
    (hp : p = (true, false) ∨ p = (false, true)) (hq : q ≠ (true, true)) :
    (parallelCx (P := P) (k := k)).d p q = 0 :=
  Classical.byContradiction fun h =>
    (show ∀ p q : Bool × Bool, (p = (true, false) ∨ p = (false, true)) →
      q ≠ (true, true) → cubeDegree q ≠ cubeDegree p + 1 from by decide)
        p q hp hq (parallelCx.d_deg p q h)

/-- Explicit parallel RII projection, including the circle correction. -/
def projection : (parallelCx (P := P) (k := k)) ⟶ Cx.single swapArcs 0 where
  f := fun p _ => match p with
    | (true, false) => survivorIso.inv
    | (false, true) => -(betaActual ≫ edgePB) ≫ survivorIso.inv
    | _ => 0
  deg := by
    rintro ⟨(_ | _), (_ | _)⟩ _ h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single (swapArcs (P := P) (k := k)) 0).d = 0 from rfl,
      Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (_ : Unit) => ?_
    change (∑ q : Bool × Bool, parallelCx.d p q ≫
      (show parallelCx.X.X q ⟶ (swapArcs (P := P) (k := k)) from match q with
        | (true, false) => survivorIso.inv
        | (false, true) => -(betaActual ≫ edgePB) ≫ survivorIso.inv
        | _ => 0)) = 0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Limits.comp_zero, add_zero, zero_add]
    by_cases hp : p = (false, false)
    · subst p
      change edgePB ≫ survivorIso.inv + edgePA ≫ (-(betaActual ≫ edgePB) ≫ survivorIso.inv) = 0
      simp only [← Category.assoc, Preadditive.comp_neg, edgePA_betaActual,
        Category.id_comp, add_neg_cancel]
    · rw [d_to_middle_zero p _ hp (Or.inl rfl), d_to_middle_zero p _ hp (Or.inr rfl),
        Limits.zero_comp, Limits.zero_comp, zero_add]

/-- Explicit parallel RII inclusion, with its cup correction on the circle vertex. -/
def inclusion : Cx.single (swapArcs (P := P) (k := k)) 0 ⟶ parallelCx where
  f := fun _ p => match p with
    | (true, false) => survivorIso.hom
    | (false, true) => survivorIso.hom ≫ (-(edgePD ≫ gammaActual))
    | _ => 0
  deg := by
    rintro _ ⟨(_ | _), (_ | _)⟩ h <;> first | rfl | exact (h rfl).elim
  comm := by
    rw [show (Cx.single (swapArcs (P := P) (k := k)) 0).d = 0 from rfl,
      Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (q : Bool × Bool) => ?_
    change (0 : (swapArcs (P := P) (k := k)) ⟶ parallelCx.X.X q) =
      ∑ p : Bool × Bool, (show swapArcs ⟶ parallelCx.X.X p from match p with
        | (true, false) => survivorIso.hom
        | (false, true) => survivorIso.hom ≫ (-(edgePD ≫ gammaActual))
        | _ => 0) ≫ parallelCx.d p q
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Limits.zero_comp, add_zero, zero_add]
    by_cases hq : q = (true, true)
    · subst q
      change 0 = survivorIso.hom ≫ edgePD +
        (survivorIso.hom ≫ (-(edgePD ≫ gammaActual))) ≫ edgePC
      simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg,
        gammaActual_edgePC, Category.comp_id, add_neg_cancel]
    · rw [d_from_middle_zero _ q (Or.inl rfl) hq,
        d_from_middle_zero _ q (Or.inr rfl) hq, Limits.comp_zero, Limits.comp_zero, zero_add]

/-- Parallel RII insertion followed by removal is exactly the matching identity. -/
theorem inclusion_projection :
    inclusion (P := P) (k := k) ≫ projection = 𝟙 (Cx.single swapArcs 0) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun () () => ?_
  rw [Cx.id_f, Mat_.id_apply_self]
  change (∑ p : Bool × Bool,
    (show (swapArcs (P := P) (k := k)) ⟶ parallelCx.X.X p from match p with
      | (true, false) => survivorIso.hom
      | (false, true) => survivorIso.hom ≫ (-(edgePD ≫ gammaActual))
      | _ => 0) ≫
    (show parallelCx.X.X p ⟶ swapArcs from match p with
      | (true, false) => survivorIso.inv
      | (false, true) => -(betaActual ≫ edgePB) ≫ survivorIso.inv
      | _ => 0)) = 𝟙 _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Limits.zero_comp, add_zero, zero_add,
    Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
  rw [← Category.assoc gammaActual betaActual (edgePB ≫ survivorIso.inv),
    gammaActual_betaActual]
  simp only [Limits.zero_comp, Limits.comp_zero, add_zero, Iso.hom_inv_id]

/-- The named parallel projection is the forward map of the proved contraction. -/
theorem projection_eq_contraction : projection (P := P) (k := k) =
    (RII.parallelEquiv (P := P) (k := k)).hom := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (_ : Unit) => ?_
  rcases p with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [projection, survivorIso, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, RII.parallelEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
    Cx.FourCubeSwap.extractIso, Cx.FourCubeSwap.toHom, Cx.RIIDiamond.equiv,
    Cx.RIIDiamond.projection, Cx.singleIso, Cx.singleMap, Iso.trans_inv, Cx.comp_f,
    Mat_.comp_apply, Cx.FourCubeSwap.toMatrix, Cx.RIIDiamond.projectionMatrix]
  all_goals simp only [Cx.single, Cx.FourCubeSwap.target, Cx.RIIDiamond.complex,
    Cx.RIIDiamond.obj, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Limits.zero_comp, zero_add, Preadditive.neg_comp, Preadditive.comp_neg, neg_zero,
    Limits.comp_zero, add_zero, Category.id_comp, Category.assoc]
  erw [Category.id_comp]

/-- The named parallel inclusion is the backward map of the proved contraction. -/
theorem inclusion_eq_contraction : inclusion (P := P) (k := k) =
    (RII.parallelEquiv (P := P) (k := k)).inv := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (_ : Unit) (p : Bool × Bool) => ?_
  rcases p with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [inclusion, survivorIso, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Preadditive.comp_neg, Category.assoc, RII.parallelEquiv, Cx.HEquiv.trans,
    Cx.HEquiv.ofIso, Cx.FourCubeSwap.extractIso, Cx.FourCubeSwap.fromHom,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.inclusion, Cx.singleIso, Cx.singleMap,
    Iso.trans_hom, Cx.comp_f, Mat_.comp_apply, Cx.RIIDiamond.inclusionMatrix,
    Cx.FourCubeSwap.fromMatrix]
  all_goals simp only [Cx.single, Cx.FourCubeSwap.target, Cx.RIIDiamond.complex,
    Cx.RIIDiamond.obj, Fintype.sum_prod_type, Fintype.sum_bool, Limits.comp_zero,
    add_zero, Limits.zero_comp, Finset.sum_const_zero, Preadditive.neg_comp, zero_add,
    Preadditive.comp_neg, Fintype.sum_unique, Category.id_comp, Category.comp_id,
    Category.assoc]
  erw [Category.comp_id]

/-- Parallel RII removal followed by insertion is homotopic to the bigon identity. -/
theorem projection_inclusion :
    Cx.Homotopic (projection (P := P) (k := k) ≫ inclusion) (𝟙 parallelCx) := by
  simpa only [projection_eq_contraction, inclusion_eq_contraction] using
    (RII.parallelEquiv (P := P) (k := k)).hom_inv

/-- The explicit parallel RII matrices with both proved round trips (F l.1272–1283). -/
def equiv : Cx.HEquiv (parallelCx (P := P) (k := k)) (Cx.single swapArcs 0) where
  hom := projection
  inv := inclusion
  hom_inv := projection_inclusion
  inv_hom := .of_eq inclusion_projection

end ExoticS4.Gl2.Tangle.FoamCat.RII.Parallel
