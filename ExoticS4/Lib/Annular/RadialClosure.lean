module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One
public import ExoticS4.Lib.Gl2.Tangle.Shift
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Closing the routed radial strand on a product disk

In X lines 4685–4695 the two feet are routed to the same side before the
closure is performed. In that disk presentation the strand has one marked cut. Tensoring
with the straight strand places the two feet and gluing just their cut closes them.
The quantum shift of closure is +1 in the paper and −1 in the stored foam shift.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory ExoticS4.Gl2 ExoticS4.Gl2.Tangle
open scoped Web

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Add the product strand, retaining its two feet as the extra boundary label
(X lines 4685–4689). -/
def place : FoamCat P k B ⥤ FoamCat P k (B ⊕ Unit) where
  obj X := FoamCat.tensor.obj X (FoamCat.curlCore (P := P) (k := k))
  map f := FoamCat.tensor.map f (𝟙 (FoamCat.curlCore (P := P) (k := k)))
  map_id X := FoamCat.tensor.map_id X FoamCat.curlCore
  map_comp f g := by simpa only [Category.id_comp] using
    FoamCat.tensor.map_comp f g (𝟙 (FoamCat.curlCore (P := P) (k := k))) (𝟙 _)

/-- Close only the two radial feet and apply the adjunction shift (X lines 4689–4693). -/
def close : FoamCat P k (B ⊕ Unit) ⥤ FoamCat P k B :=
  FoamCat.reindex Function.Embedding.inl ⋙ FoamCat.shiftFunctor P k B (-1)

/-- Closing the radial label leaves the spectator successor and cuts unchanged. -/
theorem closed_web (X : FoamCat P k B) :
    (X.web.addCircle.relabel (Equiv.optionEquivSumPUnit X.E)) = (close.obj (place.obj X)).web :=
  Web.ext (Equiv.ext fun t => by cases t <;> rfl) (Function.Embedding.ext fun _ => rfl)

/-- After routing and closing, the radial interval is the new bare circle. The
cylinder only renames its arc and keeps all the spectator cuts (X lines 4692–4695). -/
def closedCircleIso (X : FoamCat P k B) :
    close.obj (place.obj X) ≅ (X.shiftBy (-1)).circleObject :=
  let e := ((X.shiftBy (-1)).circleObject).relabelIso (Equiv.optionEquivSumPUnit X.E)
  let h := closed_web X
  { hom := FoamCat.homMk e.inv.val (h ▸ e.inv.property.of_eq (by
      change _ = (X.shift + -1) - (X.shift + 0 + -1)
      simp [FoamCat.circleObject, FoamCat.relabel]))
    inv := FoamCat.homMk e.hom.val (h ▸ e.hom.property.of_eq (by
      change _ = (X.shift + 0 + -1) - (X.shift + -1)
      simp [FoamCat.circleObject, FoamCat.relabel]))
    hom_inv_id := FoamCat.hom_ext (show _ = (close.obj (place.obj X)).web.proj from
      (congrArg Subtype.val e.inv_hom_id).trans (congrArg Web.proj h))
    inv_hom_id := FoamCat.hom_ext (congrArg Subtype.val e.hom_inv_id) }

/-- The undotted birth into the shifted closure (X lines 4689–4695). -/
def cup (X : FoamCat P k B) : X ⟶ close.obj (place.obj X) :=
  FoamCat.homMk _ ((IsFoam.birth (P := P) (k := k) X.web).of_eq
    (show -1 = (X.shift + -1) - X.shift by omega)) ≫ (closedCircleIso X).inv

/-- Removing the presented circle gives the two parallel shifts. -/
def split (X : FoamCat P k B) :
    (Mat_.embedding _).obj (close.obj (place.obj X)) ≅ (X.shiftBy (-1)).circlePair :=
  ((Mat_.embedding _).mapIso (closedCircleIso X)).trans (X.shiftBy (-1)).delooping

/-- In the disk presentation with an extra cut the disk has its birth coefficient on
each extension by the new colour (X lines 4689–4691). -/
theorem cup_entry (X : FoamCat P k B) (σ : X.E → Bool) (τ : X.E ⊕ Unit → Bool) :
    (cup X).val σ τ = Web.chi (X.web.Adm σ ∧ τ ∘ Sum.inl = σ) *
      ((P.r (τ (.inr ())))⁻¹ : Rˣ) := by
  change (X.web.birthMat P ⬝ X.web.addCircle.relabelMat _) σ τ = _
  rw [Web.mul_relabelMat_apply, Web.addCircle_adm]
  by_cases h : τ ∘ Sum.inl = σ <;> simp_all [Web.birthMat, Function.comp_def, Web.chi]

/-- Move the marked end of the subdivided closing arc onto the new strand. -/
def footRename (Y : FoamCat P k (B ⊕ Unit)) : Option Y.E ≃ Y.E ⊕ Unit :=
  (Equiv.swap (some (Y.web.out (.inr ()))) none).trans (Equiv.optionEquivSumPUnit Y.E)

/-- The saddle joining the new strand at the closed foot leaves a subdivision
of precisely the original marked web (X lines 4685–4692, F lines 1249–1253). -/
theorem saddle_web (Y : FoamCat P k (B ⊕ Unit)) :
    (Y.web.subdivide (Y.web.out (.inr ()))).relabel (footRename Y) =
      (place.obj (close.obj Y)).web.surgery
        (Sum.inl (Y.web.next (Y.web.out (.inr ())))) (Sum.inr ()) := by
  apply Web.ext
  · ext t
    simp only [Web.relabel_next, Web.subdivide, Web.surgery_next, footRename, Equiv.trans_apply,
      Equiv.swap_apply_self, Equiv.symm_trans_apply, Equiv.symm_swap]
    rw [Y.web.addCircle.next.injective.map_swap, (Equiv.optionEquivSumPUnit Y.E).injective.map_swap]
    cases t <;> rfl
  · ext b
    cases b with
    | inr u => cases u; simp [Web.subdivide, footRename]; rfl
    | inl b =>
      have h : Y.web.out (.inl b) ≠ Y.web.out (.inr ()) :=
        fun h => Sum.inl_ne_inr (Y.web.out.injective h)
      simp [Web.subdivide, footRename, Equiv.swap_apply_def, h, place, close,
        FoamCat.tensor, FoamCat.tensorObj, FoamCat.reindex, FoamCat.shiftFunctor, FoamCat.shiftObj]
      rfl

/-- The counit saddle, followed by removal of the subdivision at the actual
marked foot (X lines 4685–4692). Its raw degree +1 cancels the closure shift. -/
def cap (Y : FoamCat P k (B ⊕ Unit)) : place.obj (close.obj Y) ⟶ Y :=
  let Z := place.obj (close.obj Y)
  let a := Y.web.out (.inr ())
  let ins := Y.subdivisionIso a
  let rename := (Y.subdivide a).relabelIso (footRename Y)
  let cylinder := rename.inv ≫ ins.inv
  let saddle := IsFoam.saddle (P := P) (k := k) Z.web
    (Sum.inl (Y.web.next a)) (Sum.inr ()) Sum.inl_ne_inr
  have hc : IsFoam P k ((Y.web.subdivide a).relabel (footRename Y)) Y.web
      (Y.shift - Y.shift) cylinder.val := cylinder.property
  FoamCat.homMk _ ((saddle.comp (saddle_web Y ▸ hc)).of_eq (by
    change 1 + (Y.shift - Y.shift) = Y.shift - (Y.shift + -1 + 0)
    omega))

/-- A colouring on the cut side of the bend uses the outgoing colour of the
retained foot on the new strand. -/
def withFoot {E : Type} (σ : E → Bool) (b : Bool) : E ⊕ Unit → Bool :=
  Sum.elim σ (fun _ => b)

theorem withFoot_restrict {E : Type} (σ : E ⊕ Unit → Bool) :
    withFoot (σ ∘ Sum.inl) (σ (.inr ())) = σ :=
  funext fun i => by cases i <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The subdivision colouring in the counit cylinder before the renaming. -/
theorem withFoot_rename (Y : FoamCat P k (B ⊕ Unit)) (τ : Y.E → Bool) :
    withFoot τ (τ (Y.web.out (.inr ()))) ∘ footRename Y =
      Web.extend (τ (Y.web.out (.inr ()))) τ := by
  funext t
  cases t <;> simp [footRename, Equiv.swap_apply_def, withFoot, Web.extend]; split <;> simp_all

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Entries of the inverse subdivision and renaming cylinder in the closing saddle. -/
theorem cylinder_entry (Y : FoamCat P k (B ⊕ Unit)) (σ : Y.E ⊕ Unit → Bool) (τ : Y.E → Bool) :
    let a := Y.web.out (.inr ())
    ((Y.web.insertMat a ⬝ (Y.web.subdivide a).relabelMat (footRename Y)).transpose :
        Matrix _ _ R) σ τ = Web.chi (Y.web.Adm τ ∧ σ = withFoot τ (τ a)) := by
  dsimp only
  rw [Matrix.transpose_apply, Web.mul_relabelMat_apply, Web.insertMat, ← withFoot_rename Y,
    Web.chi_mul_chi]
  apply Web.chi_congr
  refine ⟨fun h => ⟨h.1.1, funext fun b => ?_⟩, ?_⟩
  · simpa using congrFun h.1.2 ((footRename Y).symm b)
  rintro ⟨h, rfl⟩
  exact ⟨⟨h, rfl⟩, by rw [withFoot_rename, Web.subdivide_adm]; exact ⟨h, rfl⟩⟩

/-- A closed state has matching incoming and outgoing colours at the routed foot. -/
theorem close_adm (Y : FoamCat P k (B ⊕ Unit)) (τ : Y.E → Bool) :
    (close.obj Y).web.Adm τ ↔ Y.web.Adm τ ∧ τ (Y.web.next (Y.web.out (.inr ()))) =
      τ (Y.web.out (.inr ())) := by
  change (Y.web.reindex Function.Embedding.inl).Adm τ ↔ _
  rw [Web.reindex_adm]
  exact and_congr_right fun _ => ⟨fun h => h (.inr ()) (by simp),
    fun h c hc => by cases c with
      | inl c => exact (hc ⟨c, rfl⟩).elim
      | inr u => exact h⟩

/-- The straight radial strand accepts either colour independently of the spectator. -/
theorem place_adm (X : FoamCat P k B) (σ : X.E ⊕ Unit → Bool) :
    (place.obj X).web.Adm σ ↔ X.web.Adm (σ ∘ Sum.inl) :=
  Web.tensor_adm.trans ⟨And.left, fun h => ⟨h, fun _ _ => rfl⟩⟩

/-- A nonzero entry of a map out of the placed strand determines the new colour
from the target. Its target state therefore survives closure. -/
theorem supported_foot {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (f : place.obj X ⟶ Y) {σ : X.E ⊕ Unit → Bool} {τ : Y.E → Bool}
    (h : f.val σ τ ≠ 0) :
    (close.obj Y).web.Adm τ ∧ σ (.inr ()) = τ (Y.web.out (.inr ())) := by
  obtain ⟨_, hY, ho, hi⟩ := f.property.supported _ _ h
  exact ⟨(close_adm _ _).2 ⟨hY, (congrFun hi (.inr ())).symm.trans (congrFun ho (.inr ()))⟩,
    congrFun ho (.inr ())⟩

/-- Before and after bending, the matrices have the same entries up to the
nonzero cup coefficient on the unique extension of the source colouring. -/
theorem mate_entry {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (f : place.obj X ⟶ Y) (σ : X.E → Bool) (τ : Y.E → Bool) :
    (cup X ≫ close.map f).val σ τ = ↑(P.r (τ (Y.web.out (.inr ()))))⁻¹ *
      f.val (withFoot σ (τ (Y.web.out (.inr ())))) τ := by
  change ((cup X).val ⬝ ((close.obj (place.obj X)).web.proj ⬝ f.val)) σ τ = _
  rw [← Matrix.mul_assoc, (cup X).property.supported.mul_proj, Matrix.mul_apply]
  classical
  erw [Finset.sum_eq_single (withFoot σ (τ (Y.web.out (.inr ()))))]
  · by_cases hf : f.val (withFoot σ (τ (Y.web.out (.inr ())))) τ = 0
    · simp [hf]
    · have hσ : X.web.Adm σ := (place_adm _ _).1 (f.property.supported _ _ hf).1
      rw [cup_entry, Web.chi_pos ⟨hσ, rfl⟩, one_mul]
      rfl
  · intro b _ hb
    by_cases hf : f.val b τ = 0
    · simp [hf]
    · rw [cup_entry, Web.chi_neg, zero_mul, zero_mul]
      exact fun h => hb ((withFoot_restrict b).symm.trans
        (congrArg₂ withFoot h.2 (supported_foot f hf).2))
  · simp

/-- The counit has a single possible source colouring over a given target.
The closing saddle contributes the pigment inverse to the cup coefficient. -/
theorem cap_entry (Y : FoamCat P k (B ⊕ Unit)) (σ : Y.E ⊕ Unit → Bool) (τ : Y.E → Bool) :
    (cap Y).val σ τ = Web.chi ((close.obj Y).web.Adm τ ∧
      σ = withFoot τ (τ (Y.web.out (.inr ())))) * (P.r (τ (Y.web.out (.inr ()))) : R) := by
  let a := Y.web.out (.inr ())
  change ((place.obj (close.obj Y)).web.saddleMat P (Sum.inl (Y.web.next a)) (.inr ()) ⬝
      (((Y.web.subdivide a).relabelMat (footRename Y)).transpose ⬝
        (Y.web.insertMat a).transpose)) σ τ = _
  rw [← Matrix.transpose_mul, Web.saddleMat, Matrix.diagonal_mul, cylinder_entry]
  by_cases he : σ = withFoot τ (τ a)
  · subst σ
    by_cases hc : (close.obj Y).web.Adm τ
    · obtain ⟨hY, hb⟩ := (close_adm _ _).1 hc
      simp [place_adm, withFoot, a, Web.chi, hc, hY, hb, Function.comp_def]
    · simp [place_adm, withFoot, a, Web.chi, hc, Function.comp_def]
  · simp [a] at he
    simp [Web.chi, he]

/-- A spectator foam acts as the identity on the extra strand colour. -/
theorem place_entry {X Z : FoamCat P k B} (g : X ⟶ Z) (σ : X.E ⊕ Unit → Bool)
    (υ : Z.E ⊕ Unit → Bool) :
    (place.map g).val σ υ = g.val (σ ∘ Sum.inl) (υ ∘ Sum.inl) *
      Web.chi (σ (.inr ()) = υ (.inr ())) := by
  change _ * FoamCat.curlCore.web.proj _ _ = _
  congr 1
  by_cases h : σ (.inr ()) = υ (.inr ())
  · have he : σ ∘ Sum.inr = υ ∘ Sum.inr := funext fun _ => h
    rw [he, Web.proj_apply_self, Web.chi_pos h]
    exact Web.chi_pos (fun _ _ => rfl)
  · rw [Web.proj_apply_ne _ (fun he => h (congrFun he ())), Web.chi_neg h]

/-- Unbending a matrix inserts the outgoing foot colour, multiplies by the
saddle coefficient, and vanishes on the other strand colour. -/
theorem unmate_entry {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (g : X ⟶ close.obj Y) (σ : X.E ⊕ Unit → Bool) (τ : Y.E → Bool) :
    (place.map g ≫ cap Y).val σ τ = g.val (σ ∘ Sum.inl) τ *
      (Web.chi (σ (.inr ()) = τ (Y.web.out (.inr ()))) * (P.r (τ (Y.web.out (.inr ()))) : R)) := by
  classical
  rw [FoamCat.comp_val, Matrix.mul_apply]
  erw [Finset.sum_eq_single (withFoot τ (τ (Y.web.out (.inr ()))))]
  · rw [place_entry, cap_entry]
    by_cases hg : g.val (σ ∘ Sum.inl) τ = 0
    · change (g.val (σ ∘ Sum.inl) τ * _) * _ = g.val (σ ∘ Sum.inl) τ * _
      simp only [hg, zero_mul]
    · have hc := (g.property.supported _ _ hg).2.1
      simp [withFoot, Web.chi_pos hc, mul_assoc]
  · intro b _ hb
    rw [cap_entry, Web.chi_neg (fun h => hb h.2), zero_mul, mul_zero]
  · simp

/-- The two bends are mutually inverse on genuine homogeneous disk foam Homs,
including targets in which the other cuts are connected to the radial feet. -/
def homEquiv (X : FoamCat P k B) (Y : FoamCat P k (B ⊕ Unit)) :
    (place.obj X ⟶ Y) ≃ (X ⟶ close.obj Y) where
  toFun f := cup X ≫ close.map f
  invFun g := place.map g ≫ cap Y
  left_inv f := FoamCat.hom_ext (Matrix.ext fun σ τ => by
    rw [unmate_entry, mate_entry]
    let a := Y.web.out (.inr ())
    by_cases h : σ (.inr ()) = τ a
    · have he := withFoot_restrict σ
      rw [h] at he
      rw [he, Web.chi_pos h, one_mul]
      simp [mul_comm, mul_left_comm]
    · have hf : f.val σ τ = 0 := by
        by_contra hf
        exact h (supported_foot f hf).2
      rw [Web.chi_neg h, zero_mul, mul_zero, hf])
  right_inv g := FoamCat.hom_ext (Matrix.ext fun σ τ => by
    rw [mate_entry, unmate_entry]
    change _ * (g.val σ τ * (Web.chi (τ (Y.web.out (.inr ())) = τ (Y.web.out (.inr ()))) * _)) = _
    simp [Web.chi, mul_left_comm])

/-- On the routed disk, closing on the same side with quantum shift +1 is
right adjoint to placement. Both naturality squares use composition of the
actual foam functors (X lines 4685–4695). -/
def adjunction : (place (P := P) (k := k) (B := B)) ⊣ close :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun _ _ => by
        simp [homEquiv, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun _ _ => by simp [homEquiv, Functor.map_comp, Category.assoc] }

/-- The unit of this disk adjunction is the undotted disk into the routed closure. -/
theorem adjunction_unit (X : FoamCat P k B) : adjunction.unit.app X = cup X := by
  change cup X ≫ close.map (𝟙 _) = _
  simp

/-- The unshifted component of the actual adjunction unit is the identity
matrix on the spectator web (X lines 4692–4695). The stored shifts −1 and
+1 cancel. -/
theorem unit_first (X : FoamCat P k B) :
    (adjunction.unit.app X ≫ (closedCircleIso X).hom ≫ (X.shiftBy (-1)).circleDotCap).val =
      (𝟙 X : X ⟶ X).val := by
  rw [adjunction_unit, cup, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg Subtype.val (X.shiftBy (-1)).circleCup_dotCap

/-- The component in the other summand of the routed closure is zero. Its
stored shift is −2, i.e. the paper's shift ⟨2,2⟩ (X lines 4692–4695). -/
theorem unit_second (X : FoamCat P k B) :
    adjunction.unit.app X ≫ (closedCircleIso X).hom ≫ (X.shiftBy (-1)).circleCap = 0 := by
  rw [adjunction_unit, cup, Category.assoc, Iso.inv_hom_id_assoc]
  exact FoamCat.hom_ext (Web.birthMat_mul_deathMat P X.web)

end ExoticS4.Annular.RadialClosure
