/- The common one-crossing endpoint of MM9 (Bar–Natan Fig. 12). -/
module

public import ExoticS4.Lib.Movie.MM9Endpoints
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso

/-! The two contracted cuts of MM9 have the same negative crossing. The
unresolved tangle has two different pairs of subdivision points. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM9

open CategoryTheory Equiv
open ExoticS4.Movie.MM9Endpoints (Site)
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The flat arcs are in the first summand, and the spectator arcs are in the second. -/
def endOpenWeb (v : Bool) : Web (Bool ⊕ Bool) (Bool ⊕ Bool) :=
  (Web.smoothing true).tensor (Web.smoothing (!v))

/-- The contracted cut with its actual two retained external marks. -/
def endWeb (site : Site) (v : Bool) : Web Bool (Bool ⊕ Bool) :=
  ((endOpenWeb v).reglue
    (swap (.inl false) (.inr site.joinedSpectator))).reindex site.retainedCut

/-- The actual endpoint web, with the shift of the surviving negative crossing. -/
def endSlot (site : Site) (v : Bool) : FoamCat P k Bool :=
  ⟨Bool ⊕ Bool, endWeb site v, if v then 1 else 0⟩

/-- The two terms of the contracted cut have the stated web and shift. -/
theorem end_obj (site : Site) (v : Bool) :
    (site.contracted (P := P) (k := k)).complex.X.X ((), v) = endSlot site v := by
  cases v <;> simp [Site.contracted, Site.exterior, ReidemeisterDiagram.r2Strands,
    DiagramContext.plug, Diagram.complex, endSlot, endWeb, endOpenWeb, Cx.map,
    Functor.mapMat_, Pairing.tensor, Pairing.matObj, FoamCat.reindex, FoamCat.reglue,
    FoamCat.tensor, FoamCat.tensorObj, Cx.single, Cx.twoTerm, Cx.twoTermX,
    FoamCat.negCrossing, FoamCat.swapArcs, FoamCat.surgery, Web.smoothing, Web.surgery,
    Bool.cond_false, Bool.cond_true, Equiv.swap_mul_self]

private theorem end_next (site : Site) (v : Bool) (a : Bool ⊕ Bool) :
    (endWeb site v).next a =
      (endOpenWeb v).next (swap (.inl false) (.inr site.joinedSpectator) a) := by
  have ha (b : Bool ⊕ Bool) : (endOpenWeb v).out b = b := by cases b <;> rfl
  rw [endWeb, Web.reindex_next, ← ha a, Web.reglue_next_out]
  simp only [ha]

/-- The labels resulting from inserting the two missing arcs before the
selected spectator tails. The original labels still mark the exterior. -/
def endLabels (site : Site) : Option (Option Bool) ≃ Bool ⊕ Bool where
  toFun
    | none => .inl false
    | some none => .inr (site = .left)
    | some (some b) => if b = (site = .left) then .inr (!b) else .inl true
  invFun
    | .inl false => none
    | .inl true => some (some (site = .right))
    | .inr b => if b = (site = .left) then some none else some (some (!b))
  left_inv := by
    rintro (_ | (_ | (_ | _))) <;> cases site <;> rfl
  right_inv := by
    rintro ((_ | _) | (_ | _)) <;> cases site <;> rfl

/-- The first subdivision is at the outgoing mark on the joined component. -/
def endFirst (site : Site) : Bool := site = .right

/-- The second subdivision is at the tail following the marked flat arc. -/
def endSecond (site : Site) (v : Bool) : Option Bool :=
  if v then none else some (!endFirst site)

/-- Both ends are subdivisions of the same resolved one-crossing web. -/
theorem end_web (site : Site) (v : Bool) :
    (((Web.smoothing (!v)).subdivide (endFirst site)).subdivide
      (endSecond site v)).relabel (endLabels site) = endWeb site v := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;> cases site <;> cases v <;>
      simp [end_next, endOpenWeb, Web.tensor, Web.smoothing, Web.relabel,
        Web.subdivide, Web.surgery, Web.addCircle, endLabels, endFirst, endSecond,
        Site.joinedSpectator, swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> cases site <;> rfl

/-- The two-arc normalization of the same one-crossing term. -/
def uncutEndSlot (v : Bool) : FoamCat P k Bool :=
  ⟨Bool, Web.smoothing (!v), if v then 1 else 0⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The two subdivisions realize the contracted web with its exact quantum shift. -/
theorem end_subdivided (site : Site) (v : Bool) :
    ((((uncutEndSlot (P := P) (k := k) v).subdivide (endFirst site)).subdivide
      (endSecond site v)).relabel (endLabels site)) = endSlot site v :=
  congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
    (⟨Bool ⊕ Bool, W, if v then 1 else 0⟩ : FoamCat P k Bool)) (end_web site v)

/-- The explicit subdivision program with the four arc names made visible. -/
def endSlotTerm (site : Site) (v : Bool) : FoamCat.WebRecut
    (uncutEndSlot (P := P) (k := k) v) (endSlot site v) :=
  let X := uncutEndSlot (P := P) (k := k) v
  let Y := X.subdivide (endFirst site)
  let Z := Y.subdivide (endSecond site v)
  (FoamCat.WebRecut.subdivide X (endFirst site)).then
    ((FoamCat.WebRecut.subdivide Y (endSecond site v)).then
      ((FoamCat.WebRecut.relabel Z (endLabels site)).then
        (FoamCat.WebRecut.identify (end_subdivided (P := P) (k := k) site v))))


/-- Extend the colors at the two outgoing marks through their actual two paths. -/
def endColour (site : Site) (v : Bool) (σ : Bool → Bool) : Bool ⊕ Bool → Bool :=
  let τ := Web.extend (σ (endFirst site)) σ
  Web.extend (τ (endSecond site v)) τ ∘ (endLabels site).symm

/-- The table of endpoint color extensions, in flat-then-spectator tensor order. -/
theorem endColour_table (σ : Bool → Bool) :
    endColour .left false σ = Sum.elim (fun b => σ (!b)) (fun b => σ (!b)) ∧
    endColour .left true σ = Sum.elim (fun _ => σ false) (fun b => σ (!b)) ∧
    endColour .right false σ = Sum.elim σ (fun b => σ (!b)) ∧
    endColour .right true σ = Sum.elim (fun _ => σ true) (fun b => σ (!b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext a <;> rcases a with ((_ | _) | (_ | _)) <;> rfl

private theorem endEq_val {X Y : FoamCat P k Bool} (h : X = Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    (eqToHom h).val σ τ = X.web.proj σ (τ ∘ cast (congrArg FoamCat.E h)) := by
  cases h
  rfl

/-- The constructed endpoint term sends each state to its unique subdivision
extension, with coefficient one. -/
theorem endSlotTerm_entry (site : Site) (v : Bool) (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (endSlotTerm (P := P) (k := k) site v).iso.hom.val σ τ =
      Web.chi (τ = endColour site v σ) := by
  let X := uncutEndSlot (P := P) (k := k) v
  let a := endFirst site
  let b := endSecond site v
  let Y := (X.subdivide a).subdivide b
  let e := endLabels site
  have hid : (eqToHom (end_subdivided (P := P) (k := k) site v)).val = (Y.relabel e).web.proj :=
    funext fun σ => funext fun τ => endEq_val _ σ τ
  change (X.web.insertMat a ⬝
    ((X.web.subdivide a).insertMat b ⬝
      (Y.web.relabelMat e ⬝ (eqToHom (end_subdivided (P := P) (k := k) site v)).val))) σ τ = _
  rw [hid]
  erw [(Y.relabelIso e).hom.property.supported.mul_proj]
  erw [Web.insertMat_mul_apply, Web.insertMat_mul_apply]
  have h₀ : X.web.Adm σ := by simp [X, uncutEndSlot, Web.Adm, Web.smoothing]
  let ξ := Web.extend (σ a) σ
  let η := Web.extend (ξ b) ξ
  have h₁ : (X.web.subdivide a).Adm ξ := (Web.subdivide_adm _ _ _).mpr ⟨h₀, rfl⟩
  have h₂ : Y.web.Adm η := (Web.subdivide_adm _ _ _).mpr ⟨h₁, rfl⟩
  have heq : τ ∘ e = η ↔ τ = η ∘ e.symm := by
    constructor
    · intro h
      funext u
      simp [← h]
    · intro h
      funext u
      simp [h]
  change Web.chi (X.web.Adm σ) * (Web.chi ((X.web.subdivide a).Adm ξ) *
    (Y.web.relabelMat e : Matrix _ _ R) η τ) = Web.chi (τ = η ∘ e.symm)
  simp [Web.relabelMat, Web.chi, h₀, h₁, h₂]
  by_cases h : τ ∘ e = η
  · erw [ite_eq_left h, ite_eq_left (heq.mp h)]
  · erw [ite_eq_right h, ite_eq_right (fun hh => h (heq.mpr hh))]

/-- The single negative crossing after removing the two regular subdivisions. -/
def uncutEnd : Cx (FoamCat P k Bool) :=
  FoamCat.swapArcs.negCrossing Bool.false_ne_true

/-- This uses the same quantum shifts as the two actual contracted cuts. -/
theorem uncutEnd_obj (v : Bool) :
    (uncutEnd (P := P) (k := k)).X.X v = uncutEndSlot v := by
  cases v <;> simp [uncutEnd, FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX, uncutEndSlot,
    FoamCat.swapArcs, FoamCat.surgery, Web.smoothing, Web.surgery, Equiv.swap_mul_self]

private theorem end_d_actual (site : Site) :
    (site.contracted (P := P) (k := k)).complex.d ((), false) ((), true) =
      (FoamCat.reindex site.retainedCut).map
        ((FoamCat.reglue (swap (.inl false) (.inr site.joinedSpectator))).map
          ((FoamCat.tensor.tensor (Cx.single FoamCat.swapArcs 0) uncutEnd).d
            ((), false) ((), true))) := rfl

private theorem end_singleSign :
    (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).sgn () () = 𝟙 _ := by
  simp only [Cx.sgn, Mat_.id_apply_self]
  change (0 : ℤ).negOnePow • 𝟙 (FoamCat.swapArcs (P := P) (k := k)) =
    𝟙 (FoamCat.swapArcs (P := P) (k := k))
  simp

/-- The single actual endpoint differential is a diagonal saddle on the
spectator tails, restricted to admissible colors of the entire cut. -/
theorem end_d_val (site : Site) :
    ((site.contracted (P := P) (k := k)).complex.d ((), false) ((), true)).val =
      Matrix.diagonal (fun σ : Bool ⊕ Bool → Bool =>
        Web.chi ((endWeb site false).Adm σ ∧ σ (.inr false) = σ (.inr true)) *
          (P.r (σ (.inr false)) : R)) := by
  erw [end_d_actual, FoamCat.RII.tensor_d_apply]
  have hd : (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0).d () () = 0 := rfl
  simp only [hd, Pairing.map_zero_left, zero_add, end_singleSign]
  change ((endWeb site false).proj ⬝ Web.tmul
    (Web.smoothing true).proj ((Web.smoothing true).saddleMat P false true)) = _
  simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have ha (ξ : Bool → Bool) : (Web.smoothing true).Adm ξ := by simp [Web.Adm, Web.smoothing]
  simp only [ha, true_and, Web.chi_pos, one_mul, Function.comp_apply]
  rw [← mul_assoc, Web.chi_mul_chi]

/-- Keep the two homological positions and add the flat context index. -/
def endVertex : Bool ≃ Unit × Bool where
  toFun v := ((), v)
  invFun v := v.2
  left_inv _ := rfl
  right_inv v := by rcases v with ⟨⟨⟩, _⟩; rfl

/-- The two subdivision cylinders at an actual one-crossing level. -/
def endBlock (site : Site) (v : Bool) :
    (uncutEnd (P := P) (k := k)).X.X v ≅ (site.contracted.complex.X.X (endVertex v)) :=
  eqToIso (uncutEnd_obj v) ≪≫ (endSlotTerm site v).iso ≪≫ (eqToIso (end_obj site v)).symm

private theorem endTransport_val {X Y X' Y' : FoamCat P k Bool} (hX : X = X') (hY : Y = Y')
    (f : X' ⟶ Y') (σ : X'.E → Bool) (τ : Y'.E → Bool) :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm).val
      (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) =
      f.val σ τ := by
  cases hX
  cases hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The actual endpoint normalization preserves exactly the extended color. -/
theorem endBlock_entry (site : Site) (v : Bool) (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (endBlock (P := P) (k := k) site v).hom.val
      (σ ∘ cast (congrArg FoamCat.E (uncutEnd_obj v)))
      (τ ∘ cast (congrArg FoamCat.E (end_obj site v))) = Web.chi (τ = endColour site v σ) := by
  change (eqToHom (uncutEnd_obj v) ≫ (endSlotTerm site v).iso.hom ≫
    eqToHom (end_obj site v).symm).val _ _ = _
  rw [endTransport_val (uncutEnd_obj v) (end_obj site v)]
  exact endSlotTerm_entry site v σ τ

private theorem end_admissible_constant (site : Site) (v : Bool) (p : Bool) :
    (endWeb site v).Adm (fun _ => p) := by
  simp [Web.Adm]

private theorem end_deg (site : Site) (v : Bool) :
    (site.contracted (P := P) (k := k)).complex.deg ((), v) = if v then 1 else 0 := by
  cases v <;> rfl

private theorem end_d_zero (site : Site) (v w : Bool) (h : v = true ∨ w = false) :
    (site.contracted (P := P) (k := k)).complex.d ((), v) ((), w) = 0 := by
  by_contra hd
  have hh := (site.contracted (P := P) (k := k)).complex.d_deg ((), v) ((), w) hd
  rw [end_deg, end_deg] at hh
  cases v <;> cases w <;> norm_num at h <;> norm_num at hh

private theorem uncut_d_zero (v w : Bool) (h : v = true ∨ w = false) :
    (uncutEnd (P := P) (k := k)).d v w = 0 := by
  cases v <;> cases w <;> first | rfl | simp at h

/-- Each endpoint subdivision commutes with the actual negative crossing edge. -/
theorem end_edge (site : Site) (v w : Bool) :
    (uncutEnd (P := P) (k := k)).d v w ≫ (endBlock site w).hom =
      (endBlock site v).hom ≫
        ((site.contracted (P := P) (k := k)).complex.d (endVertex v) (endVertex w)) := by
  by_cases h : v = true ∨ w = false
  · have hd : (site.contracted (P := P) (k := k)).complex.d (endVertex v) (endVertex w) = 0 :=
      end_d_zero site v w h
    rw [uncut_d_zero v w h, hd, Limits.comp_zero, Limits.zero_comp]
  have hv : v = false := by cases v <;> simp_all
  have hw : w = true := by cases w <;> simp_all
  subst v
  subst w
  change (uncutEnd (P := P) (k := k)).d false true ≫ (endBlock site true).hom =
      (endBlock site false).hom ≫ ((site.contracted (P := P) (k := k)).complex.d
        ((), false) ((), true))
  apply FoamCat.hom_ext
  have hi (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
      (endBlock (P := P) (k := k) site false).hom.val σ τ =
        Web.chi (τ = endColour site false σ) := endBlock_entry site false σ τ
  have ho (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
      (endBlock (P := P) (k := k) site true).hom.val σ τ =
        Web.chi (τ = endColour site true σ) := endBlock_entry site true σ τ
  rw [FoamCat.comp_val, FoamCat.comp_val, end_d_val]
  change (Web.smoothing true).saddleMat P false true ⬝ _ = _
  ext σ τ
  change Bool → Bool at σ
  change Bool ⊕ Bool → Bool at τ
  simp only [Web.saddleMat, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, ho]
  have hA : (Web.smoothing true).Adm σ := by simp [Web.Adm, Web.smoothing]
  by_cases hσ : σ false = σ true
  · have hc (u : Bool) : endColour site u σ = fun _ => σ true := by
      have ht (b : Bool) : σ b = σ true := by cases b <;> simp [hσ]
      cases site <;> cases u <;> funext a <;> rcases a with (a | a) <;>
        simp [(endColour_table σ).1, (endColour_table σ).2.1, (endColour_table σ).2.2.1,
          (endColour_table σ).2.2.2, ht]
    by_cases hτ : τ = fun _ => σ true
    · subst τ
      have hp := end_admissible_constant site false (σ true)
      simp [Web.chi, hA, hσ, hc]
      exact fun hh => (hh hp).elim
    · simp [Web.chi, hA, hσ, hc]
      split_ifs <;> rfl
  · by_cases hτ : τ = endColour site false σ
    · subst τ
      have hx : endColour site false σ (.inr false) ≠ endColour site false σ (.inr true) := by
        cases site <;> simp [(endColour_table σ).1, (endColour_table σ).2.2.1, Ne.symm hσ]
      simp [Web.chi, hA, hσ, hx]
    · simp [Web.chi, hA, hσ, hτ]

/-- The constructed chain cylinder from a common negative crossing to either
contracted level. -/
def endIso (site : Site) :
    uncutEnd (P := P) (k := k) ≅ (site.contracted.complex) :=
  Cx.coordinateIso _ _ endVertex (endBlock site) (fun v => by cases v <;> rfl) (end_edge site)

/-- Extending the two outgoing colors is admissible at either contracted cut. -/
theorem endColour_adm (site : Site) (v : Bool) (σ : Bool → Bool) :
    (endWeb site v).Adm (endColour site v σ) := by
  have h₀ : (Web.smoothing (!v)).Adm σ := by simp [Web.Adm, Web.smoothing]
  let ξ := Web.extend (σ (endFirst site)) σ
  let η := Web.extend (ξ (endSecond site v)) ξ
  have h₁ : ((Web.smoothing (!v)).subdivide (endFirst site)).Adm ξ :=
    (Web.subdivide_adm _ _ _).mpr ⟨h₀, rfl⟩
  have h₂ : (((Web.smoothing (!v)).subdivide (endFirst site)).subdivide (endSecond site v)).Adm η :=
    (Web.subdivide_adm _ _ _).mpr ⟨h₁, rfl⟩
  rw [← end_web site v, Web.relabel_adm]
  simpa [endColour, Function.comp_def] using h₂

end ExoticS4.Gl2.Tangle.MovieMove.MM9
