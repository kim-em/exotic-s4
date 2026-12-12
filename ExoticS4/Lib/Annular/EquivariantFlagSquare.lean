module

public import ExoticS4.Lib.Annular.WindingQuotient
public import ExoticS4.Lib.Annular.FlagQuotientAtlas
public import ExoticS4.Lib.Annular.RadialBirthTest

/-!
# The equivariant left realization square and flag-bundle duality

On the rank-two flag atlas `p : BI^g → BΠ` (X 4673–4717):
1. `flagAtlasNegOne_acyclic` shows `O(-1)` is acyclic in every cohomological degree,
   and `flagAtlasSymTwo` identifies `H⁰(O(2)) ≃ Sym² V` frame-independently with no
   higher direct images.
2. Given the equivariant left realization square `square : pull ⋙ radial ≅ parallel ⋙ place`,
   the canonical comparison `restrictionComparison : p^* D → D_T` automatically
   satisfies the untwisted `FlagMorphismComparison` whenever `p.unit` is an
   isomorphism (`untwistedComparisonOfUnitIso`).
3. Identifying the universal flag-atlas quotient movie with the geometric crossing
   quotient `q : place(wire) → L` via the same left realization square
   (`EquivariantQuotientMovie`) supplies the twisted `FlagMorphismComparison`,
   which together with `windingQuotientMate` yields both direct-image equations
   of (7.3) (`flagConeEquations`).
4. Relative duality `push ⊣ pShriek` and generation by `O, O(-1)` then force the
   duality mate `C ⟶ pShriek(D⟨2,2⟩)` to be an isomorphism (`coneIsoRelativeDual`,
   X 4709–4717).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

section Atlas

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

universe u

variable {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V] (b : Module.Basis (Fin 2) R V)

local notation "S" => homogeneousSubmodule R V

include b in
/-- On the rank-two flag atlas, `O(-1)` has no cohomology in any degree
(X 4709–4715). -/
theorem flagAtlasNegOne_acyclic (i : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf S (-1)) i) := by
  cases i with
  | zero => exact subsingleton_cohomology_zero_twistingSheaf_of_neg (by decide : (-1 : ℤ) < 0) b
  | succ i => exact flagAtlasHigher b (-1) le_rfl i

/-- Global sections of `O(2)` on the rank-two flag atlas are `Sym² V`
(X 4723–4725). -/
def flagAtlasSymTwo : Cohomology (Proj.twistingSheaf S 2) 0 ≃ₗ[R] homogeneousSubmodule R V 2 :=
  cohomologyZeroTwistingSheafLinearEquiv 2 b

/-- The identification `H⁰(O(2)) ≃ Sym² V` is independent of the frame of the wire
(X 4723–4725). -/
theorem flagAtlasSymTwo_frame (b' : Module.Basis (Fin 2) R V) :
    flagAtlasSymTwo b = flagAtlasSymTwo b' := by
  ext s
  obtain ⟨v, rfl⟩ := (flagAtlasSymTwo b).symm.surjective s
  rw [LinearEquiv.apply_symm_apply, flagAtlasSymTwo, flagAtlasSymTwo,
    cohomologyZeroTwistingSheafLinearEquiv_symm_apply,
    ← cohomologyZeroTwistingSheafLinearEquiv_symm_apply 2 b',
    LinearEquiv.apply_symm_apply]

include b in
/-- Higher direct images of `O(2)` vanish on the rank-two flag atlas (X 4724). -/
theorem flagAtlasSymTwo_higher (i : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf S 2) (i + 1)) :=
  flagAtlasHigher b 2 (by decide) i

end Atlas

section Square

open CategoryTheory Limits Pretriangulated

variable {B F P R : Type*} [Category* B] [Category* F] [Category* P] [Category* R]
  {pull : B ⥤ F} {push : F ⥤ B} {parallel : B ⥤ P} {coeff : P ⥤ B}
  {radial : F ⥤ R} {flag : R ⥤ F} {place : P ⥤ R} {close : R ⥤ P}
  (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag) (j : place ⊣ close)
  (square : pull ⋙ radial ≅ parallel ⋙ place)

/-- The canonical comparison `p^* D → D_T` obtained as the radial mate of the
left realization square on `coeff(one)` (X 4675). -/
def restrictionComparison (one : P) :
    pull.obj (coeff.obj one) ⟶ flag.obj (place.obj one) :=
  r.homEquiv _ _ (square.hom.app (coeff.obj one) ≫ place.map (a.counit.app one))

/-- When `Rp_* p^* D ≅ D` via the adjunction unit `p.unit`, the canonical
comparison `restrictionComparison` satisfies the untwisted
`FlagMorphismComparison` for the identity morphism on `place(one)`
(X 4703–4705). -/
def untwistedComparisonOfUnitIso (one : P) [IsIso (p.unit.app (coeff.obj one))] :
    FlagMorphismComparison p a r square (𝟙 (place.obj one))
      (restrictionComparison a r square one) where
  source := (asIso (p.unit.app (coeff.obj one))).symm
  target := Iso.refl _
  comm := by
    simp only [Iso.symm_inv, asIso_hom, Iso.refl_hom, Category.comp_id,
      restrictionComparison]
    have htri : pull.map (p.unit.app (coeff.obj one)) ≫ p.counit.app (pull.obj (coeff.obj one)) =
        𝟙 (pull.obj (coeff.obj one)) := p.left_triangle_components (coeff.obj one)
    rw [← Category.assoc, htri, Category.id_comp]
    simpa only [Adjunction.homEquiv_counit, Functor.id_obj, Category.comp_id] using
      (r.homEquiv _ _).symm_apply_apply
        (square.hom.app (coeff.obj one) ≫ place.map (a.counit.app one))

/-- The equivariant left realization square identifying the universal
flag-atlas quotient movie with the geometric crossing quotient `q : place(wire) → L`
(X 4681–4685, 4705–4708). -/
structure EquivariantQuotientMovie (twist : F ⥤ F) (one wire : P) {L : R}
    (q : place.obj wire ⟶ L) where
  /-- Universal flag-atlas quotient morphism `p^*(D ⊗ V) → p^* D ⊗ L`, corresponding
  to `v ↦ ι(v)/1` on `FlagQuotientAtlas`. -/
  univQuot : pull.obj (coeff.obj wire) ⟶ twist.obj (pull.obj (coeff.obj one))
  /-- Projection formula on the quotient line: the mate of `univQuot` identifies
  `D ⊗ V` with `Rp_*(p^* D ⊗ L)`. -/
  [mateIso : IsIso (p.homEquiv (coeff.obj wire) (twist.obj (pull.obj (coeff.obj one))) univQuot)]
  /-- Radial projection formula identifying `D_T ⊗ L` with `flag(L)`. -/
  target : twist.obj (flag.obj (place.obj one)) ≅ flag.obj L
  /-- Equivariant left realization square: the radial realization of the universal
  quotient composed with `twist(p^* D → D_T)` equals the geometric crossing quotient `q`. -/
  movie_eq :
    radial.map (univQuot ≫ twist.map (restrictionComparison a r square one) ≫ target.hom) ≫
      r.counit.app L =
    square.hom.app (coeff.obj wire) ≫ place.map (a.counit.app wire) ≫ q

attribute [instance] EquivariantQuotientMovie.mateIso

/-- Extract the twisted `FlagMorphismComparison` for
`twist.map (restrictionComparison ...)` from the equivariant
universal-quotient = crossing-quotient square (X 4705–4708). -/
def EquivariantQuotientMovie.twistedComparison {twist : F ⥤ F} {one wire : P} {L : R}
    {q : place.obj wire ⟶ L}
    (M : EquivariantQuotientMovie p a r square twist one wire q) :
    FlagMorphismComparison p a r square q (twist.map (restrictionComparison a r square one)) where
  source := (asIso (p.homEquiv _ _ M.univQuot)).symm
  target := M.target
  comm := by
    have hpull :
        pull.map (p.homEquiv _ _ M.univQuot) ≫
          p.counit.app (twist.obj (pull.obj (coeff.obj one))) = M.univQuot := by
      simpa only [Adjunction.homEquiv_counit] using (p.homEquiv _ _).symm_apply_apply M.univQuot
    simp only [Iso.symm_inv, asIso_hom]
    rw [← Category.assoc, ← Category.assoc, hpull, Category.assoc]
    exact M.movie_eq

section Duality

variable [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [Preadditive F] [HasZeroObject F] [HasShift F ℤ]
  [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F]
  [push.CommShift ℤ] [push.IsTriangulated]

/-- Derive both direct-image equations of (7.3) (`Rp_* C ≅ shifted` and
`Rp_*(C ⊗ L) = 0`) for the cone `C` of `restrictionComparison : p^* D → D_T`,
from the unit projection formula, the equivariant quotient movie square, the
closed crossing quotient isomorphism, and the split birth delooping
(X 4675–4708). -/
theorem flagConeEquations (T : Triangle F) (hT : T ∈ distTriang F)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    (one wire : P) {L : R} (q : place.obj wire ⟶ L) [IsIso (j.homEquiv _ _ q)]
    (hsrc : T.obj₁ = pull.obj (coeff.obj one))
    (htgt : T.obj₂ = flag.obj (place.obj one))
    (hmor : T.mor₁ = eqToHom hsrc ≫ restrictionComparison a r square one ≫ eqToHom htgt.symm)
    [IsIso (p.unit.app (coeff.obj one))]
    (M : EquivariantQuotientMovie p a r square twist one wire q)
    (plain shifted : B) [HasBinaryBiproduct plain shifted]
    (deloop : Arrow.mk (coeff.map (j.unit.app one)) ≅
      Arrow.mk (biprod.inl : plain ⟶ plain ⊞ shifted)) :
    Nonempty (push.obj T.obj₃ ≅ shifted) ∧ IsZero (push.obj (twist.obj T.obj₃)) := by
  cases T with
  | mk' obj₁ obj₂ obj₃ mor₁ mor₂ mor₃ =>
    dsimp only at hsrc htgt hmor
    subst hsrc
    subst htgt
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hmor
    subst hmor
    exact flagConeImages p a r j square _ hT twist one wire q
      (untwistedComparisonOfUnitIso p a r square one) M.twistedComparison plain shifted deloop

/-- Relative duality on the projective-line flag bundle (X 4709–4717): given
the direct-image equations (7.3) (`push.obj C ≅ S` and `IsZero (push.obj (twist.obj C))`),
the trace isomorphism `IsIso (duality.counit.app S)`, vanishing of `push (twist (pShriek S))`
(corresponding to `RΓ(ℙ¹, O(-1)) = 0`), and generation by `O` and `L`, the relative
duality mate `C ⟶ pShriek.obj S` is an isomorphism. -/
theorem isIso_relativeDualMate {pShriek : B ⥤ F} (duality : push ⊣ pShriek)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    {C : F} {S : B} (e₀ : push.obj C ≅ S)
    (hC : IsZero (push.obj (twist.obj C)))
    (hS : IsZero (push.obj (twist.obj (pShriek.obj S))))
    [IsIso (duality.counit.app S)]
    (generates : ∀ Z : F, IsZero (push.obj Z) → IsZero (push.obj (twist.obj Z)) → IsZero Z) :
    IsIso (duality.homEquiv C S e₀.hom) := by
  let φ : C ⟶ pShriek.obj S := duality.homEquiv C S e₀.hom
  obtain ⟨K, g, h, htri⟩ := distinguished_cocone_triangle φ
  have hpushIso : IsIso (push.map φ) := by
    have hcomp : push.map φ ≫ duality.counit.app S = e₀.hom := by
      simpa only [φ, Adjunction.homEquiv_counit] using
        (duality.homEquiv C S).symm_apply_apply e₀.hom
    have : IsIso (push.map φ ≫ duality.counit.app S) := hcomp.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right (push.map φ) (duality.counit.app S)
  have hK₀ : IsZero (push.obj K) :=
    (push.mapTriangle.obj (Triangle.mk φ g h)).isZero₃_of_isIso₁ (push.map_distinguished _ htri)
      hpushIso
  have hK₁ : IsZero (push.obj (twist.obj K)) :=
    (((twist ⋙ push).mapTriangle.obj (Triangle.mk φ g h)).rotate).isZero₂_of_isZero₁₃
      (rot_of_distTriang _ ((twist ⋙ push).map_distinguished _ htri))
      hS
      ((shiftFunctor B 1).map_isZero hC)
  exact ((Triangle.mk φ g h).isZero₃_iff_isIso₁ htri).mp (generates K hK₀ hK₁)

/-- Combining `flagConeEquations` and `isIso_relativeDualMate`: from the
equivariant left realization square, universal quotient movie identification,
crossing quotient isomorphism, and relative duality on the flag bundle, the
comparison cone `T.obj₃` is isomorphic to `pShriek.obj shifted` (X 4675–4717). -/
theorem coneIsoRelativeDual (T : Triangle F) (hT : T ∈ distTriang F)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    {pShriek : B ⥤ F} (duality : push ⊣ pShriek)
    (one wire : P) {L : R} (q : place.obj wire ⟶ L) [IsIso (j.homEquiv _ _ q)]
    (hsrc : T.obj₁ = pull.obj (coeff.obj one))
    (htgt : T.obj₂ = flag.obj (place.obj one))
    (hmor : T.mor₁ = eqToHom hsrc ≫ restrictionComparison a r square one ≫ eqToHom htgt.symm)
    [IsIso (p.unit.app (coeff.obj one))]
    (M : EquivariantQuotientMovie p a r square twist one wire q)
    (plain shifted : B) [HasBinaryBiproduct plain shifted]
    (deloop : Arrow.mk (coeff.map (j.unit.app one)) ≅
      Arrow.mk (biprod.inl : plain ⟶ plain ⊞ shifted))
    [IsIso (duality.counit.app shifted)]
    (hS : IsZero (push.obj (twist.obj (pShriek.obj shifted))))
    (generates : ∀ Z : F, IsZero (push.obj Z) → IsZero (push.obj (twist.obj Z)) → IsZero Z) :
    Nonempty (T.obj₃ ≅ pShriek.obj shifted) := by
  obtain ⟨⟨e₀⟩, hC⟩ := flagConeEquations p a r j square T hT twist one wire q
    hsrc htgt hmor M plain shifted deloop
  have := isIso_relativeDualMate duality twist e₀ hC hS generates
  exact ⟨asIso (duality.homEquiv T.obj₃ shifted e₀.hom)⟩

end Duality

end Square

end ExoticS4.Annular
