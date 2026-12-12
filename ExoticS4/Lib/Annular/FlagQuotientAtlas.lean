module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-!
# The universal quotient on the rank-two flag atlas

On the projective line of quotients of a rank-two bundle, the map from the
wire to the sections of the universal quotient sends a vector to its
homogeneous section. This calculation works over an arbitrary trivializing
affine base (X 4673–4685, 4705–4708).
-/

@[expose] public noncomputable section

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

namespace ExoticS4.Annular

universe u

variable {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (b : Module.Basis (Fin 2) R V)

local notation "S" => homogeneousSubmodule R V

/-- The scalar pushforward on the rank-two flag atlas (X 4703–4705). -/
def flagAtlasScalars : Cohomology (Proj.twistingSheaf S 0) 0 ≃ₗ[R] R :=
  (cohomologyZeroTwistingSheafLinearEquiv 0 b).trans (homogeneousSubmoduleZeroEquiv R V)

/-- Sections of the quotient line are the wire in the quotient convention for
projective space, with the degree-one symmetric algebra identification (X 4705–4708). -/
def flagAtlasQuotient : Cohomology (Proj.twistingSheaf S 1) 0 ≃ₗ[R] V :=
  (cohomologyZeroTwistingSheafLinearEquiv 1 b).trans (homogeneousSubmoduleOneEquiv R V)

/-- The inverse takes the specific vector to its own universal quotient section
on the entire atlas (X 4705–4708). -/
theorem flagAtlasQuotient_section (v : V) :
    (flagAtlasQuotient b).symm v = (cohomologyZeroBaseLinearEquiv R _ _).symm
      (Proj.toTwistingSheaf S (j := 1) rfl ⊤
        ⟨SymmetricAlgebra.ι R V v, ι_mem_homogeneousSubmodule R V v⟩) := by
  rw [flagAtlasQuotient, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    cohomologyZeroTwistingSheafLinearEquiv_symm_apply]
  rw [show (homogeneousSubmoduleOneEquiv R V).symm v = ⟨_, ι_mem_homogeneousSubmodule R V v⟩ from
    Subtype.ext (coe_homogeneousSubmoduleOneEquiv_symm_apply R V v)]

/-- The quotient-line evaluation on sections is independent of the frame of the
wire: both inverses produce the *same section* of the twisting sheaf on the
whole projective line (X 4681–4685, 4705–4708). -/
theorem flagAtlasQuotient_frame (b' : Module.Basis (Fin 2) R V) :
    flagAtlasQuotient b = flagAtlasQuotient b' := by
  ext s
  obtain ⟨v, rfl⟩ := (flagAtlasQuotient b).symm.surjective s
  rw [LinearEquiv.apply_symm_apply, flagAtlasQuotient_section b,
    ← flagAtlasQuotient_section b', LinearEquiv.apply_symm_apply]

/-- On an affine test, transport the source and target presentations of a
quotient and evaluate the universal homogeneous section of the transported
vector. The value is the transported value of the original section. This
holds over arbitrary coefficient rings and for arbitrary quotient lines
(X 4681–4685, 4705–4708). -/
theorem flagAtlasQuotient_evaluation {Q Q' : Type u} [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] (l : V →ₗ[R] Q) (g : V ≃ₗ[R] V) (t : Q ≃ₗ[R] Q')
    (s : Cohomology (Proj.twistingSheaf S 1) 0) :
    let v := flagAtlasQuotient b s
    let moved := (cohomologyZeroBaseLinearEquiv R _ _).symm
      (Proj.toTwistingSheaf S (j := 1) rfl ⊤
        ⟨SymmetricAlgebra.ι R V (g v), ι_mem_homogeneousSubmodule R V (g v)⟩)
    (t.toLinearMap.comp (l.comp g.symm.toLinearMap)) (flagAtlasQuotient b moved) = t (l v) := by
  dsimp only
  rw [← flagAtlasQuotient_section b, LinearEquiv.apply_symm_apply]
  simp

include b in
/-- The scalar and quotient-line calculations have no higher direct-image
terms on the affine atlas (X 4681–4684, 4703–4708). -/
theorem flagAtlasHigher (m : ℤ) (hm : -1 ≤ m) (i : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf S m) (i + 1)) :=
  b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by simpa using (show -2 < m by omega))
    (Nat.succ_pos i)

end ExoticS4.Annular
