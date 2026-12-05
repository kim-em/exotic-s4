/-
Sign-normalized local Hom certificates (paper F l.1272–1283; Bar-Natan Section 8.3).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic

/-!
# Local Hom reduction and coefficient normalization

This is the algebraic implication used by Bar-Natan's local method (Section 8.3) and Astra
Section 3.E. A move owner must provide the actual two clips, a homotopy-reflecting bending /
cancellation reduction, a spanning theorem for the resulting local Hom, and a coefficient
functional normalized to take the generator to 1. Equality of the two tested coefficients
then implies an honest homotopy, and `DiagramContext.map_homotopic` extends it to exteriors.

No instance for a Carter–Saito move is asserted here. In particular, rank one alone does not
prove a movie comparison: the coefficient equality is a separate argument, and an arbitrary
pair of maps cannot be called a specific movie move merely by supplying this interface.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

namespace Cx

variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]

/-- Scalar multiplication of an actual chain map, entry by entry. -/
def smulMap (c : k) {K L : Cx A} (φ : K ⟶ L) : K ⟶ L where
  f i j := c • φ.f i j
  deg i j h := φ.deg i j (fun h' => h ((congrArg (c • ·) h').trans (smul_zero c)))
  comm := by
    apply Mat_.hom_ext
    intro i j
    change (∑ t, K.d i t ≫ (c • φ.f t j)) = ∑ t, (c • φ.f i t) ≫ L.d t j
    simpa only [Mat_.comp_apply, Linear.comp_smul, Linear.smul_comp, ← Finset.smul_sum]
      using congrArg (fun f => c • f i j) φ.comm

/-- After bending, every local Hom class is a scalar multiple of the displayed generator.
The coefficient test respects homotopy and takes `c • generator` to exactly `c`. These are
proof obligations on a concrete local model, not consequences of this structure declaration. -/
structure SimpleLocalHom (B D : Cx A) where
  generator : B ⟶ D
  spans : ∀ φ : B ⟶ D, ∃ c : k, Homotopic φ (smulMap c generator)
  coefficient : (B ⟶ D) → k
  coefficient_homotopic : ∀ {φ ψ}, Homotopic φ ψ → coefficient φ = coefficient ψ
  coefficient_smul : ∀ c : k, coefficient (smulMap c generator) = c

namespace SimpleLocalHom

variable {B D : Cx A}

/-- The scalar multiplying the generator is the tested coefficient. -/
theorem normalized (S : SimpleLocalHom (k := k) B D) (φ : B ⟶ D) :
    Homotopic φ (smulMap (S.coefficient φ) S.generator) := by
  obtain ⟨c, h⟩ := S.spans φ
  have hc : S.coefficient φ = c := (S.coefficient_homotopic h).trans (S.coefficient_smul c)
  exact hc.symm ▸ h

/-- The nonzero coefficient computation removes the remaining scalar, including its sign. -/
theorem compare (S : SimpleLocalHom (k := k) B D) {φ ψ : B ⟶ D}
    (h : S.coefficient φ = S.coefficient ψ) : Homotopic φ ψ :=
  (S.normalized φ).trans ((Homotopic.of_eq
    (congrArg (fun c => smulMap c S.generator) h)).trans (S.normalized ψ).symm)

end SimpleLocalHom

/-- The reduction supplied by a concrete bending and cancellation construction. Reflection
of homotopy is a theorem to prove for that construction; it cannot be inferred from a tag. -/
structure LocalHomReduction (K L B D : Cx A) where
  bend : (K ⟶ L) → (B ⟶ D)
  unbend : (B ⟶ D) → (K ⟶ L)
  unbend_homotopic : ∀ {φ ψ}, Homotopic φ ψ → Homotopic (unbend φ) (unbend ψ)
  unbend_bend : ∀ φ, Homotopic (unbend (bend φ)) φ

namespace LocalHomReduction

variable {K L B D : Cx A}

/-- Homotopy of the bent maps implies homotopy before bending. -/
theorem reflect (R : LocalHomReduction K L B D) {φ ψ : K ⟶ L}
    (h : Homotopic (R.bend φ) (R.bend ψ)) : Homotopic φ ψ :=
  (R.unbend_bend φ).symm.trans ((R.unbend_homotopic h).trans (R.unbend_bend ψ))

/-- The local certificate conclusion: honest homotopy, without a sign quotient. -/
theorem compare (R : LocalHomReduction K L B D) (S : SimpleLocalHom (k := k) B D)
    {φ ψ : K ⟶ L} (h : S.coefficient (R.bend φ) = S.coefficient (R.bend ψ)) :
    Homotopic φ ψ :=
  R.reflect (S.compare h)

/-- The usual movie normalization checks the displayed nonzero coefficient on both clips. -/
theorem compare_one (R : LocalHomReduction K L B D) (S : SimpleLocalHom (k := k) B D)
    {φ ψ : K ⟶ L} (hφ : S.coefficient (R.bend φ) = 1)
    (hψ : S.coefficient (R.bend ψ) = 1) : Homotopic φ ψ :=
  R.compare S (hφ.trans hψ.symm)

/-- Cancellation by explicit homotopy equivalences is a local Hom reduction. Its formulas
are compositions of the displayed maps; no representative is chosen from an existence proof. -/
def ofHEquivs (eK : HEquiv K B) (eL : HEquiv L D) : LocalHomReduction K L B D where
  bend φ := eK.inv ≫ φ ≫ eL.hom
  unbend φ := eK.hom ≫ φ ≫ eL.inv
  unbend_homotopic h := (h.comp_left eL.inv).comp_right eK.hom
  unbend_bend φ := by
    have h₁ := (eK.hom_inv.comp_left φ).comp_left (eL.hom ≫ eL.inv)
    simp only [Category.id_comp, Category.assoc] at h₁
    simpa only [Category.assoc, Category.comp_id] using h₁.trans (eL.hom_inv.comp_right φ)

end LocalHomReduction

end Cx

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- A local coefficient-one certificate extends to any presented exterior. Supplying an
instance for a specific Carter–Saito move still requires its concrete clips and maps. -/
theorem movie_comparison_in_context {C C' : Type} (H : DiagramContext P k C C')
    {X Y : Diagram P k C} {B D : Cx (FoamCat P k C)}
    (red : Cx.LocalHomReduction X.complex Y.complex B D)
    (simple : Cx.SimpleLocalHom (k := k) B D) {φ ψ : X.complex ⟶ Y.complex}
    (hφ : simple.coefficient (red.bend φ) = 1) (hψ : simple.coefficient (red.bend ψ) = 1) :
    Cx.Homotopic (H.map φ) (H.map ψ) :=
  H.map_homotopic (red.compare_one simple hφ hψ)

end ExoticS4.Gl2.Tangle
