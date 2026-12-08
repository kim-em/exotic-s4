/- MM6 up to a unit (ETW Lemma 4.12, l.1900–1924; F l.1201–1232, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.StackScalar

/-!
# The two sides of MM6 agree up to a unit

The common target `2- 1-` of the two sides is invertible under stacking, so its endomorphisms
are multiples of the identity. The two homotopy equivalences therefore differ by a unit of the
coefficient ring. The value of the unit is not computed here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle

namespace Cx
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]
  {K L : Cx A}

/-- Two homotopy equivalences into a complex whose endomorphisms are multiples of the identity
differ by a unique unit. -/
theorem SimpleLocalHom.existsUnique_unit (S : SimpleLocalHom (k := k) L L)
    (hS : S.generator = 𝟙 L) (e e' : HEquiv K L) :
    ∃! u : kˣ, Homotopic e'.hom (smulMap (u : k) e.hom) := by
  have key (e e' : HEquiv K L) :
      Homotopic e'.hom (smulMap (S.coefficient (e.inv ≫ e'.hom)) e.hom) := by
    have h := (S.normalized (e.inv ≫ e'.hom)).comp_right e.hom
    rw [hS, comp_smulMap, Category.comp_id, ← Category.assoc] at h
    have h' := e.hom_inv.comp_left e'.hom
    rw [Category.id_comp] at h'
    exact h'.symm.trans h
  have inj {a b : k} (h : Homotopic (smulMap a e.hom) (smulMap b e.hom)) : a = b := by
    have h₁ (c : k) : Homotopic (e.inv ≫ smulMap c e.hom) (smulMap c S.generator) := by
      have := e.inv_hom.comp_left (smulMap c (𝟙 L))
      rwa [comp_smulMap, Category.comp_id, Category.id_comp, ← comp_smulMap, ← hS] at this
    have h₂ := S.coefficient_homotopic ((h₁ a).symm.trans ((h.comp_right e.inv).trans (h₁ b)))
    rwa [S.coefficient_smul, S.coefficient_smul] at h₂
  have mul (a b : k) (f : K ⟶ L) : smulMap a (smulMap b f) = smulMap (a * b) f :=
    hom_ext (funext fun i => funext fun j => (mul_smul a b (f.f i j)).symm)
  have smul (a : k) {f g : K ⟶ L} (h : Homotopic f g) : Homotopic (smulMap a f) (smulMap a g) := by
    have := h.comp_left (smulMap a (𝟙 L))
    rwa [comp_smulMap, comp_smulMap, Category.comp_id, Category.comp_id] at this
  have one : smulMap (1 : k) e.hom = e.hom :=
    hom_ext (funext fun i => funext fun j => one_smul k (e.hom.f i j))
  have hab : S.coefficient (e.inv ≫ e'.hom) * S.coefficient (e'.inv ≫ e.hom) = 1 := by
    have h := (key e' e).trans (smul _ (key e e'))
    rw [mul, mul_comm] at h
    exact (inj ((Homotopic.of_eq one).trans h)).symm
  exact ⟨⟨_, _, hab, (mul_comm _ _).trans hab⟩, key e e',
    fun v hv => Units.ext (inj (hv.symm.trans (key e e')))⟩

end Cx

namespace Movie.MM6
open CategoryTheory ReidemeisterThree

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The braid `2- 1-` is inverse to `1+ 2+`. -/
def survivingInverse : StackInverse (P := P) (k := k) survivingPair
    (stack (first true) (second true)) :=
  (StackInverse.crossing false false).stack (StackInverse.crossing true false)

/-- The two sides of MM6 are homotopic up to a unique unit of the coefficient ring
(ETW Lemma 4.12, l.1900–1924). -/
theorem uniform_homotopic_mixed (hinj : Function.Injective (algebraMap k R)) :
    ∃! u : kˣ, Cx.Homotopic (uniformEquivalence (P := P) (k := k)).hom
      (Cx.smulMap (u : k) mixedEquivalence.hom) :=
  (survivingInverse.simple hinj).existsUnique_unit rfl mixedEquivalence uniformEquivalence

end Movie.MM6

end ExoticS4.Gl2.Tangle
