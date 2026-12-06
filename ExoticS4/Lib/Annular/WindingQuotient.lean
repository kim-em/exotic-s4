module

public import ExoticS4.Lib.Annular.RadialPushforwardTests
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# The two closed windings and transport across the flag square

X 4696–4708 applies the parallel fiber to the closed crossing triangle.
Its two middle bidegrees determine the unordered pair of shifts before the
marked quotient chooses their order. The square comparing restriction with
placement transports the right adjoints and their arrows.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory Limits Pretriangulated

section Fiber

variable {P : Type*} [Category* P] [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
  [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P]
  {A : Type*} [Category* A] [Abelian A]

/-- A single shifted wire in each outer term, and the two nonzero bidegrees
of the delooped middle term, determine both closed shifts (X 4696–4701).
Exactness is used independently in each bidegree. -/
theorem closedWindingShifts (T : Triangle P) (hT : T ∈ distTriang P)
    (fiber : ℤ × ℤ → P ⥤ A) [∀ d, (fiber d).IsHomological]
    {h l : ℤ × ℤ}
    (sub : ∀ d, d ≠ h → IsZero ((fiber d).obj T.obj₁))
    (quot : ∀ d, d ≠ l → IsZero ((fiber d).obj T.obj₃))
    (plain : ¬ IsZero ((fiber (0, 0)).obj T.obj₂))
    (shifted : ¬ IsZero ((fiber (2, 2)).obj T.obj₂)) :
    (h = (2, 2) ∧ l = (0, 0)) ∨ (h = (0, 0) ∧ l = (2, 2)) := by
  have cover (d) (hd : ¬ IsZero ((fiber d).obj T.obj₂)) : d = h ∨ d = l :=
    or_iff_not_imp_left.mpr fun nh => Classical.byContradiction fun nl => hd
      (((fiber d).map_distinguished_exact T hT).isZero_of_both_isZero (sub d nh) (quot d nl))
  have distinct : ((0, 0) : ℤ × ℤ) ≠ (2, 2) := by decide
  rcases cover _ plain with p | p <;> rcases cover _ shifted with s | s
  · exact (distinct (p.trans s.symm)).elim
  · exact Or.inr ⟨p.symm, s.symm⟩
  · exact Or.inl ⟨s.symm, p.symm⟩
  · exact (distinct (p.trans s.symm)).elim

variable {k : Type*} [Field k] [Linear k P] {R : Type*} [Category* R] [Preadditive R]
  [HasZeroObject R] [HasShift R ℤ] [∀ n : ℤ, (shiftFunctor R n).Additive] [Pretriangulated R]
  {i : P ⥤ R} {j : R ⥤ P} [j.CommShift ℤ] [j.IsTriangulated] [j.PreservesZeroMorphisms]

/-- The ordered shift calculation on the closed crossing triangle. The geometric
input on each smoothing gives a shift of the wire with initially unknown
bidegree. The quotient arrow itself distinguishes the two (X 4696–4702). -/
theorem windingQuotientMate (adj : i ⊣ j) (wire : ℤ × ℤ → P)
    {H L : R} (inc : H ⟶ i.obj (wire (0, 0))) (q : i.obj (wire (0, 0)) ⟶ L)
    (δ : L ⟶ H⟦(1 : ℤ)⟧) (ht : Triangle.mk inc q δ ∈ distTriang R) (hq : q ≠ 0)
    (fiber : ℤ × ℤ → P ⥤ A) [∀ d, (fiber d).IsHomological]
    (pure : ∀ d e, d ≠ e → IsZero ((fiber d).obj (wire e)))
    (plain : ¬ IsZero ((fiber (0, 0)).obj (j.obj (i.obj (wire (0, 0))))))
    (shifted : ¬ IsZero ((fiber (2, 2)).obj (j.obj (i.obj (wire (0, 0))))))
    {h l : ℤ × ℤ} (eh : j.obj H ≅ wire h) (el : j.obj L ≅ wire l)
    (negative : Subsingleton (wire (0, 0) ⟶ wire (2, 2)))
    (scalar : ∀ f : wire (0, 0) ⟶ wire (0, 0), ∃ r : k, f = r • 𝟙 _) :
    h = (2, 2) ∧ l = (0, 0) ∧ IsIso (adj.homEquiv _ _ q) := by
  have shifts := closedWindingShifts _ (j.map_distinguished _ ht) fiber
    (fun d hd => (pure d h hd).of_iso ((fiber d).mapIso eh))
    (fun d hd => (pure d l hd).of_iso ((fiber d).mapIso el)) plain shifted
  have nz : adj.homEquiv _ _ q ≠ 0 := fun hzero => hq ((adj.homEquiv _ _).injective
    (hzero.trans (by simp [Adjunction.homEquiv_unit])))
  rcases shifts with ⟨hh, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hh, rfl, isIso_closed_quotient adj q hq (Or.inl ⟨el⟩) negative scalar⟩
  · exact (nz ((cancel_mono el.hom).mp (by
      simpa using negative.elim (adj.homEquiv _ _ q ≫ el.hom) 0))).elim

end Fiber

section Transport

variable {B F P R : Type*} [Category* B] [Category* F] [Category* P] [Category* R]
  {pull : B ⥤ F} {push : F ⥤ B} {parallel : B ⥤ P} {coeff : P ⥤ B}
  {radial : F ⥤ R} {flag : R ⥤ F} {place : P ⥤ R} {close : R ⥤ P}
  (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag) (j : place ⊣ close)
  (square : pull ⋙ radial ≅ parallel ⋙ place)

/-- The enhancement comparing the two *left* realizations identifies the
pushed radial coefficient with the coefficient of the closed radial object
(X 4663–4666, 4703–4708). -/
def flagPushIso : flag ⋙ push ≅ close ⋙ coeff :=
  ((p.comp r).ofNatIsoLeft square).rightAdjointUniq (a.comp j)

/-- Transport of an actual placed arrow under the flag comparison. The identity
reads as the geometric birth and a quotient reads as its mate (X 4692–4708).
Both readings use the same isomorphism of right adjoints. -/
theorem flagPushIso_mate {X : P} {Y : R} (f : place.obj X ⟶ Y) :
    p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
      place.map (a.counit.app X) ≫ f)) ≫ (flagPushIso p a r j square).hom.app Y =
      coeff.map (j.homEquiv _ _ f) := by
  let left := (p.comp r).ofNatIsoLeft square
  let right := a.comp j
  let g : (parallel ⋙ place).obj (coeff.obj X) ⟶ Y := place.map (a.counit.app X) ≫ f
  have transport : left.homEquiv _ _ g ≫ (left.rightAdjointUniq right).hom.app Y =
      right.homEquiv _ _ g := by
    simp only [Adjunction.homEquiv_unit, Category.assoc,
      (left.rightAdjointUniq right).hom.naturality,
      Adjunction.unit_rightAdjointUniq_hom_app_assoc]
  simpa only [left, right, flagPushIso, Adjunction.homEquiv_ofNatIsoLeft_apply,
    Adjunction.comp_homEquiv, Equiv.trans_apply, g, j.homEquiv_naturality_left,
    a.homEquiv_naturality_right, Functor.id_obj, ← a.homEquiv_symm_id, Equiv.apply_symm_apply,
    Category.id_comp] using transport

/-- Charts for the source and target of one flag test. The equation is checked
on the radial side *before* computing the pushforward of the comparison
(X 4703–4708). -/
structure FlagArrowChart {X : P} {Y : R} {U V : F} (f : place.obj X ⟶ Y) (g : U ⟶ V) where
  /-- The projection-formula chart at the parallel input of this test (X 4703–4708). -/
  source : push.obj U ≅ coeff.obj X
  /-- Read the target as the coefficient of the specified open radial object (X 4703–4708). -/
  target : V ≅ flag.obj Y
  read : radial.map (pull.map source.inv ≫ p.counit.app U ≫ g ≫ target.hom) ≫ r.counit.app Y =
    square.hom.app (coeff.obj X) ≫ place.map (a.counit.app X) ≫ f

/-- Identify a *pushed arrow* by checking its underlying comparison on the left
realization. The source chart includes the flag unit, as in the projection
formula. Its target is the counit of the coefficient adjunction. This applies
both to the birth (take the identity) and to the universal quotient
(X 4703–4708). -/
def flagPushArrowIso {X : P} {Y : R} {U V : F} (f : place.obj X ⟶ Y)
    (g : U ⟶ V) (chart : FlagArrowChart p a r square f g) :
    Arrow.mk (push.map g) ≅ Arrow.mk (coeff.map (j.homEquiv _ _ f)) := by
  obtain ⟨source, target, read⟩ := chart
  let right := push.mapIso target ≪≫ (flagPushIso p a r j square).app Y
  refine Arrow.isoMk source right ?_
  have e := flagPushIso_mate p a r j square f
  rw [← read] at e
  have undo (z : pull.obj (coeff.obj X) ⟶ flag.obj Y) :
      r.homEquiv (pull.obj (coeff.obj X)) Y (radial.map z ≫ r.counit.app Y) = z := by
    simpa only [Adjunction.homEquiv_counit] using (r.homEquiv _ _).apply_symm_apply z
  rw [undo] at e
  have normal : p.homEquiv (coeff.obj X) (flag.obj Y)
      (pull.map source.inv ≫ p.counit.app U ≫ g ≫ target.hom) =
      source.inv ≫ push.map g ≫ push.map target.hom := by
    rw [p.homEquiv_naturality_left, p.homEquiv_naturality_right, ← p.homEquiv_symm_id]
    simp only [Functor.id_obj, Equiv.apply_symm_apply, Category.id_comp, Functor.map_comp]
  rw [normal] at e
  change source.hom ≫ coeff.map (j.homEquiv _ _ f) =
    push.map g ≫ push.map target.hom ≫ (flagPushIso p a r j square).hom.app Y
  rw [← e]
  simp

variable [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [Preadditive F] [HasZeroObject F] [HasShift F ℤ]
  [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F]
  [push.CommShift ℤ] [push.IsTriangulated]

/-- Both direct images of the *same* flag comparison cone, from the two unpushed
counit readings. The first arrow is the split birth and the second is the
mate of the actual universal quotient (X 4692–4708, equation (7.3)). -/
theorem flagConeImages (T : Triangle F) (hT : T ∈ distTriang F)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    (one wire : P) {L : R} (q : place.obj wire ⟶ L) [IsIso (j.homEquiv _ _ q)]
    (birth : FlagArrowChart p a r square (𝟙 (place.obj one)) T.mor₁)
    (quotient : FlagArrowChart p a r square q (twist.map T.mor₁))
    (plain shifted : B) [HasBinaryBiproduct plain shifted]
    (deloop : Arrow.mk (coeff.map (j.unit.app one)) ≅
      Arrow.mk (biprod.inl : plain ⟶ plain ⊞ shifted)) :
    Nonempty (push.obj T.obj₃ ≅ shifted) ∧ IsZero (push.obj (twist.obj T.obj₃)) := by
  have untwisted := flagPushArrowIso p a r j square _ _ birth
  rw [j.homEquiv_id] at untwisted
  let cone := exists_iso_of_arrow_iso (push.mapTriangle.obj T) _ (push.map_distinguished T hT)
    (binaryBiproductTriangle_distinguished plain shifted) (untwisted ≪≫ deloop)
  exact ⟨⟨Triangle.π₃.mapIso cone.choose⟩, radialTwistedCone T hT (twist ⋙ push) coeff _
    (flagPushArrowIso p a r j square _ _ quotient)⟩

end Transport
end ExoticS4.Annular
