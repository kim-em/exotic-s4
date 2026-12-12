/-
Flagship pure-library assembly of dg transformation towers, dg bimodules, twisted and nilpotent
cones, dg shifts, finite and infinite perfect hulls, split-generator Morita invariance, and
end-to-end Route S Morita descent (Paper F §2.4 & §3 l.299–311, 1328–1340; nodes K.0, K.3,
K.3d, K.3m).
-/
module

public import ExoticS4.Lib.Strict.DGTower
public import ExoticS4.Lib.Strict.DGTowerMap
public import ExoticS4.Lib.Strict.DGBimodule
public import ExoticS4.Lib.Strict.DGCone
public import ExoticS4.Lib.Strict.DGConeNil
public import ExoticS4.Lib.Strict.DGConeTwist
public import ExoticS4.Lib.Strict.DGShift
public import ExoticS4.Lib.Strict.DGHull
public import ExoticS4.Lib.Strict.DGHullCone
public import ExoticS4.Lib.Strict.DGHullShift
public import ExoticS4.Lib.Strict.DGHullExact
public import ExoticS4.Lib.Strict.DGHullInf
public import ExoticS4.Lib.Strict.Generators
public import ExoticS4.Lib.Strict.GeneratorsCohomology
public import ExoticS4.Lib.Strict.GeneratorsMorita

/-!
# DG Hull, Twisted-Cone, Shift, and Morita-Tower Assembly

This pure-library assembly unifies all fifteen strict dg-tower, cone, shift, hull, and
split-generator leaves of `ExoticS4/Lib/Strict/` into one cohesive Route S Morita-invariance
and twisted-cone interface:

1. **Section 1 — DG Transformation Towers & DG Bimodules Package** (`DGTower`, `DGTowerMap`,
   `DGBimodule`): algebraic calculus of `DGCoeff.Hom`, strict naturality of the degree-`0`
   comparison equivalence `DGCoeff.cohomologyEquiv`, categorical composition and whiskering of
   `StrictNatTrans`, canonical embeddings into `DGCoeff.Hom` and `Bimodule.Hom` reconciling
   `StrictNatTrans.toTowerH0` with `Bimodule.Hom.diagonalToTowerH0`, full-subcategory restriction
   of strict dg bimodules, and the bundled `DGBimoduleQuasiIsoPackage` and
   `LinearSourceComparisonPackage`.
2. **Section 2 — DG Cones, Nilpotent Twisted Cones & DG Shifts Package** (`DGCone`, `DGConeNil`,
   `DGConeTwist`, `DGShift`): functoriality of `flat`, `twist`, and `regrade` on `DGCoeff.Hom`,
   strict commutation of twisting and regrading, regraded cones, the shift-free cone bridge from
   degree-`0` closed maps and odd shifts, iterated label-filtration bounds for `coneDefect`, and
   the bundled `DGConeNilPackage`, `DGShiftMoritaPackage`, and `DGOddRetractPackage`.
3. **Section 3 — DG Hull Closure, Cone, Shift, Exactness & Infinity-Tower Package** (`DGHull`,
   `DGHullCone`, `DGHullShift`, `DGHullExact`, `DGHullInf`): closure-operator properties of
   `DGLinCat.InHull` (monotonicity, idempotence, even retracts, binary sums, shifted cones,
   constant regrades, and trilinear tensor products), functoriality of `HullFunctor`, unification
   of finite-hull and infinite-hull Morita equivalences, two-out-of-three and generator
   independence for arbitrary hulls, Morita descent of `DGCoeff.Hom` and `Bimodule.Hom`
   quasi-isomorphisms from generators to the entire perfect hull, and the bundled
   `DGHullMoritaPackage`.
4. **Section 4 — Split Generators, Cohomological Generation & Morita Invariance Package**
   (`Generators`, `GeneratorsCohomology`, `GeneratorsMorita`): exact identification of
   `(Coeff.extendMap S).cohomology` as the splitting-independent inverse of
   `Coeff.restrictCohomologyEquiv`, groupoid coherence of `Coeff.generatorsCohomologyEquiv`,
   degree-`0` compatibility with `DGCoeff.cohomologyEquiv` and `DGLinCat.InHull`, rigidity-level
   unique `H^0` lifting and detection on split generators, and the bundled
   `SplitGeneratorsMoritaPackage` and `RigidSplitGeneratorsPackage`.
5. **Section 5 — Master DG-Hull & Morita-Tower Unifying Assembly**: top-level bundled interfaces
   `DGHullMoritaMaster` (over any commutative ring `k`) and `DGHullMoritaQuasiIsoMaster` (over a
   field `K` or linear projective generators) delivering end-to-end Morita reduction, strict
   natural transformation detection, bilinear tensor extension, cone/shift invariance, and
   generator-checked bimodule quasi-isomorphism descent across all fifteen leaves.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.DGHullMoritaTowerAssembly

/-! ## 1. DG Transformation Towers & DG Bimodules Package -/

section TowerBimodulePackage

open DGCat GComplex TensorProduct Fam

variable {k : Type} [CommRing k]

/-! ### Algebraic calculus and `Degree0` comparison for `DGCoeff.Hom` -/

/-- Extensionality for morphisms of dg bimodule coefficients. -/
theorem dgCoeffHom_ext {C : DGLinCat k} {M N : DGCoeff C} {F G : DGCoeff.Hom M N}
    (h : ∀ a b, F.app a b = G.app a b) : F = G := by
  cases F
  cases G
  congr
  funext a b
  exact h a b

/-- Left identity law for composition of `DGCoeff.Hom`. -/
theorem dgCoeffHom_id_comp {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N) :
    (DGCoeff.Hom.id N).comp F = F :=
  dgCoeffHom_ext fun _ _ => LinearMap.id_comp _

/-- Right identity law for composition of `DGCoeff.Hom`. -/
theorem dgCoeffHom_comp_id {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N) :
    F.comp (DGCoeff.Hom.id M) = F :=
  dgCoeffHom_ext fun _ _ => LinearMap.comp_id _

/-- Associativity of composition of `DGCoeff.Hom`. -/
theorem dgCoeffHom_comp_assoc {C : DGLinCat k} {M N P Q : DGCoeff C}
    (H : DGCoeff.Hom P Q) (G : DGCoeff.Hom N P) (F : DGCoeff.Hom M N) :
    (H.comp G).comp F = H.comp (G.comp F) :=
  dgCoeffHom_ext fun _ _ => LinearMap.comp_assoc _ _ _

/-- Restriction of the identity `DGCoeff.Hom` is the identity. -/
theorem dgCoeffHom_restrict_id {C : DGLinCat k} {I : Type} (M : DGCoeff C) (ι : I → C.Obj) :
    (DGCoeff.Hom.id M).restrict ι = DGCoeff.Hom.id (M.restrict ι) := rfl

/-- Restriction of `DGCoeff.Hom` preserves composition. -/
theorem dgCoeffHom_restrict_comp {C : DGLinCat k} {I : Type} {M N P : DGCoeff C}
    (G : DGCoeff.Hom N P) (F : DGCoeff.Hom M N) (ι : I → C.Obj) :
    (G.comp F).restrict ι = (G.restrict ι).comp (F.restrict ι) := rfl

/-- Over a degree-`0` source `C.Degree0`, a morphism `F : DGCoeff.Hom M N` induces a map between
the underlying linear-source Hochschild towers `(M.toCoeff h0).tower → (N.toCoeff h0).tower`. -/
def dgCoeffHomToCoeffTowerMap {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (h0 : C.Degree0) : Tower.Map (M.toCoeff h0).tower (N.toCoeff h0).tower :=
  (N.towerMap h0).comp (F.toTowerMap.comp (M.towerMapInv h0))

/-- The degree-`0` comparison equivalence `DGCoeff.cohomologyEquiv` is strictly natural with
respect to every `DGCoeff.Hom`. -/
theorem cohomologyEquiv_natural {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (h0 : C.Degree0) (n : ℤ) (c : M.tower.Cohomology n) :
    N.cohomologyEquiv h0 n (F.toTowerMap.cohomology n c) =
      (dgCoeffHomToCoeffTowerMap F h0).cohomology n (M.cohomologyEquiv h0 n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- Naturality of `DGCoeff.cohomologyEquiv` as an equality of linear maps. -/
theorem cohomologyEquiv_natural_lm {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (h0 : C.Degree0) (n : ℤ) :
    (N.cohomologyEquiv h0 n).toLinearMap ∘ₗ F.toTowerMap.cohomology n =
      (dgCoeffHomToCoeffTowerMap F h0).cohomology n ∘ₗ (M.cohomologyEquiv h0 n).toLinearMap :=
  LinearMap.ext (cohomologyEquiv_natural F h0 n)

/-- Over a degree-`0` source, a morphism of dg coefficients induces a bijection on dg tower
cohomology if and only if its induced map on the underlying linear-source tower does. -/
theorem toTowerMap_cohomology_bijective_iff_toCoeff {C : DGLinCat k} {M N : DGCoeff C}
    (F : DGCoeff.Hom M N) (h0 : C.Degree0) (n : ℤ) :
    Function.Bijective (F.toTowerMap.cohomology n) ↔
      Function.Bijective ((dgCoeffHomToCoeffTowerMap F h0).cohomology n) := by
  have hsq :
      ⇑(N.cohomologyEquiv h0 n) ∘ ⇑(F.toTowerMap.cohomology n) =
        ⇑((dgCoeffHomToCoeffTowerMap F h0).cohomology n) ∘ ⇑(M.cohomologyEquiv h0 n) :=
    funext (cohomologyEquiv_natural F h0 n)
  constructor
  · intro hF
    have hcomp :
        Function.Bijective
          (⇑((dgCoeffHomToCoeffTowerMap F h0).cohomology n) ∘ ⇑(M.cohomologyEquiv h0 n)) := by
      rw [← hsq]
      exact (N.cohomologyEquiv h0 n).bijective.comp hF
    exact (Function.Bijective.of_comp_iff _ (M.cohomologyEquiv h0 n).bijective).mp hcomp
  · intro hC
    have hcomp :
        Function.Bijective (⇑(N.cohomologyEquiv h0 n) ∘ ⇑(F.toTowerMap.cohomology n)) := by
      rw [hsq]
      exact hC.comp (M.cohomologyEquiv h0 n).bijective
    exact (Function.Bijective.of_comp_iff' (N.cohomologyEquiv h0 n).bijective _).mp hcomp

/-- Functoriality of `Tower.Map.cohomologyEquivOfConeColExact` under composition of maps of towers
with exact cone columns. -/
theorem towerConeEquiv_comp {T₁ T₂ T₃ : Tower k} (F : Tower.Map T₁ T₂) (G : Tower.Map T₂ T₃)
    (hF : ∀ s t, (Tower.cone F).ColExact s t) (hG : ∀ s t, (Tower.cone G).ColExact s t)
    (n : ℤ) (c : T₁.Cohomology n) :
    (G.comp F).cohomology n c =
      G.cohomologyEquivOfConeColExact hG n (F.cohomologyEquivOfConeColExact hF n c) := by
  rw [Tower.Map.cohomology_comp]
  rfl

/-- Composition of two maps of towers with exact cone columns induces a bijection on cohomology in
every degree. -/
theorem towerCone_bijective_comp {T₁ T₂ T₃ : Tower k} (F : Tower.Map T₁ T₂) (G : Tower.Map T₂ T₃)
    (hF : ∀ s t, (Tower.cone F).ColExact s t) (hG : ∀ s t, (Tower.cone G).ColExact s t)
    (n : ℤ) :
    Function.Bijective ((G.comp F).cohomology n) := by
  rw [Tower.Map.cohomology_comp]
  exact (G.cohomology_bijective_of_cone_colExact hG n).comp
    (F.cohomology_bijective_of_cone_colExact hF n)

/-! ### Categorical operations on `StrictNatTrans` and embeddings into `DGCoeff.Hom` -/

/-- The identity strict natural transformation on a dg functor `U`. -/
def strictNatTransId {C C' : DGCat k} (U : DGFunctor C C') : StrictNatTrans U U where
  app a := C'.id (U.obj a)
  closed a := C'.id_closed (U.obj a)
  mem_hPart a := Submodule.mem_iSup_of_mem 0 (C'.id_deg (U.obj a))
  natural _ _ _ := (C'.id_comp _ _ _).trans (C'.comp_id _ _ _).symm

/-- Vertical composition of strict degree-`0` natural transformations. -/
def strictNatTransComp {C C' : DGCat k} {U V W : DGFunctor C C'}
    (θ : StrictNatTrans V W) (η : StrictNatTrans U V) : StrictNatTrans U W where
  app a := (C'.comp (U.obj a) (V.obj a) (W.obj a)).f (θ.app a ⊗ₜ η.app a)
  closed a := by
    rw [(C'.comp _ _ _).d_tmul, θ.closed, η.closed, zero_tmul, tmul_zero, map_zero, add_zero]
  mem_hPart a := by
    have h := (C'.comp (U.obj a) (V.obj a) (W.obj a)).tmul_mem_hPart (θ.mem_hPart a) (η.mem_hPart a)
    rwa [add_zero] at h
  natural a b f := by
    calc
      (C'.comp _ _ _).f ((C'.comp _ _ _).f (θ.app b ⊗ₜ η.app b) ⊗ₜ (U.map a b).f f)
          = (C'.comp _ _ _).f (θ.app b ⊗ₜ (C'.comp _ _ _).f (η.app b ⊗ₜ (U.map a b).f f)) :=
            C'.assoc _ _ _ _ ((U.map a b).f f) (η.app b) (θ.app b)
      _ = (C'.comp _ _ _).f (θ.app b ⊗ₜ (C'.comp _ _ _).f ((V.map a b).f f ⊗ₜ η.app a)) := by
            rw [η.natural]
      _ = (C'.comp _ _ _).f ((C'.comp _ _ _).f (θ.app b ⊗ₜ (V.map a b).f f) ⊗ₜ η.app a) :=
            (C'.assoc _ _ _ _ (η.app a) ((V.map a b).f f) (θ.app b)).symm
      _ = (C'.comp _ _ _).f ((C'.comp _ _ _).f ((W.map a b).f f ⊗ₜ θ.app a) ⊗ₜ η.app a) := by
            rw [θ.natural]
      _ = (C'.comp _ _ _).f ((W.map a b).f f ⊗ₜ (C'.comp _ _ _).f (θ.app a ⊗ₜ η.app a)) :=
            C'.assoc _ _ _ _ (η.app a) (θ.app a) ((W.map a b).f f)

/-- Left whiskering of a strict natural transformation by a dg functor `F`. -/
def strictNatTransWhiskerLeft {B C C' : DGCat k} (F : DGFunctor B C) {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) : StrictNatTrans (F.comp U) (F.comp V) where
  app b := η.app (F.obj b)
  closed b := η.closed (F.obj b)
  mem_hPart b := η.mem_hPart (F.obj b)
  natural a b f := η.natural (F.obj a) (F.obj b) ((F.map a b).f f)

/-- Right whiskering of a strict natural transformation by a dg functor `G`. -/
def strictNatTransWhiskerRight {C C' D' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) (G : DGFunctor C' D') :
    StrictNatTrans (U.comp G) (V.comp G) where
  app a := (G.map (U.obj a) (V.obj a)).f (η.app a)
  closed a := by
    change (D'.Hom (G.obj (U.obj a)) (G.obj (V.obj a))).d ((G.map (U.obj a) (V.obj a)).f (η.app a))
      = 0
    rw [← (G.map (U.obj a) (V.obj a)).comm_apply (η.app a), η.closed, map_zero]
  mem_hPart a := (G.map (U.obj a) (V.obj a)).map_mem_hPart (η.mem_hPart a)
  natural a b f := by
    change (D'.comp _ _ _).f ((G.map _ _).f (η.app b) ⊗ₜ (G.map _ _).f ((U.map a b).f f)) =
      (D'.comp _ _ _).f ((G.map _ _).f ((V.map a b).f f) ⊗ₜ (G.map _ _).f (η.app a))
    rw [← G.map_comp, ← G.map_comp, η.natural]

/-- Left identity law for `strictNatTransComp`. -/
theorem strictNatTrans_id_comp {C C' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) : strictNatTransComp (strictNatTransId V) η = η :=
  StrictNatTrans.ext fun a => C'.id_comp (U.obj a) (V.obj a) (η.app a)

/-- Right identity law for `strictNatTransComp`. -/
theorem strictNatTrans_comp_id {C C' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) : strictNatTransComp η (strictNatTransId U) = η :=
  StrictNatTrans.ext fun a => C'.comp_id (U.obj a) (V.obj a) (η.app a)

/-- Associativity of `strictNatTransComp`. -/
theorem strictNatTrans_comp_assoc {C C' : DGCat k} {U V W Z : DGFunctor C C'}
    (ζ : StrictNatTrans W Z) (θ : StrictNatTrans V W) (η : StrictNatTrans U V) :
    strictNatTransComp (strictNatTransComp ζ θ) η =
      strictNatTransComp ζ (strictNatTransComp θ η) :=
  StrictNatTrans.ext fun a => C'.assoc (U.obj a) (V.obj a) (W.obj a) (Z.obj a)
    (η.app a) (θ.app a) (ζ.app a)

/-- Restricting the identity strict natural transformation yields the identity. -/
theorem strictNatTrans_restrict_id {C C' : DGCat k} {I : Type} (U : DGFunctor C C')
    (ι : I → C.Obj) :
    (strictNatTransId U).restrict ι = strictNatTransId (U.restrict ι) := rfl

/-- Restriction of strict natural transformations preserves composition. -/
theorem strictNatTrans_restrict_comp {C C' : DGCat k} {I : Type} {U V W : DGFunctor C C'}
    (θ : StrictNatTrans V W) (η : StrictNatTrans U V) (ι : I → C.Obj) :
    (strictNatTransComp θ η).restrict ι =
      strictNatTransComp (θ.restrict ι) (η.restrict ι) := rfl

/-- Postcomposition with `θ : StrictNatTrans V W` induces a morphism of dg bimodule coefficients
`natDGCoeff U V → natDGCoeff U W`. -/
def strictNatTransPostCompHom {C C' : DGCat k} (U : DGFunctor C C') {V W : DGFunctor C C'}
    (θ : StrictNatTrans V W) : DGCoeff.Hom (natDGCoeff U V) (natDGCoeff U W) where
  app a b := comp₂ C'.toLin (U.obj a) (V.obj b) (W.obj b) (θ.app b)
  app_l a {b b'} g x := by
    change (C'.comp _ _ _).f (θ.app b' ⊗ₜ (C'.comp _ _ _).f ((V.map b b').f g ⊗ₜ x)) =
      (C'.comp _ _ _).f ((W.map b b').f g ⊗ₜ (C'.comp _ _ _).f (θ.app b ⊗ₜ x))
    rw [← C'.assoc, θ.natural, C'.assoc]
  app_r {a a'} b f x := by
    change (C'.comp _ _ _).f (θ.app b ⊗ₜ (C'.comp _ _ _).f (x ⊗ₜ (U.map a a').f f)) =
      (C'.comp _ _ _).f ((C'.comp _ _ _).f (θ.app b ⊗ₜ x) ⊗ₜ (U.map a a').f f)
    exact (C'.assoc _ _ _ _ ((U.map a a').f f) x (θ.app b)).symm
  app_d a b x := by
    change (C'.comp _ _ _).f (θ.app b ⊗ₜ (C'.Hom _ _).d x) =
      (C'.Hom _ _).d ((C'.comp _ _ _).f (θ.app b ⊗ₜ x))
    rw [(C'.comp _ _ _).d_tmul, θ.closed, zero_tmul, map_zero, zero_add,
      GComplex.sgn_of_mem_hPart_zero _ (θ.mem_hPart b)]
  app_sgn a b x := by
    change (C'.comp _ _ _).f (θ.app b ⊗ₜ (C'.Hom _ _).sgn x) =
      (C'.Hom _ _).sgn ((C'.comp _ _ _).f (θ.app b ⊗ₜ x))
    rw [← (C'.comp _ _ _).sgn_apply (θ.app b ⊗ₜ x)]
    change (C'.comp _ _ _).f (θ.app b ⊗ₜ (C'.Hom _ _).sgn x) =
      (C'.comp _ _ _).f ((C'.Hom _ _).sgn (θ.app b) ⊗ₜ (C'.Hom _ _).sgn x)
    rw [GComplex.sgn_of_mem_hPart_zero _ (θ.mem_hPart b)]
  app_deg a b t x hx := by
    have h := (C'.comp (U.obj a) (V.obj b) (W.obj b)).tmul_mem_hPart (θ.mem_hPart b) hx
    rwa [zero_add] at h

/-- Precomposition with `η : StrictNatTrans U V` induces a morphism of dg bimodule coefficients
`natDGCoeff V W → natDGCoeff U W`. -/
def strictNatTransPreCompHom {C C' : DGCat k} {U V : DGFunctor C C'} (W : DGFunctor C C')
    (η : StrictNatTrans U V) : DGCoeff.Hom (natDGCoeff V W) (natDGCoeff U W) where
  app a b := (comp₂ C'.toLin (U.obj a) (V.obj a) (W.obj b)).flip (η.app a)
  app_l a {b b'} g x := by
    change (C'.comp _ _ _).f ((C'.comp _ _ _).f ((W.map b b').f g ⊗ₜ x) ⊗ₜ η.app a) =
      (C'.comp _ _ _).f ((W.map b b').f g ⊗ₜ (C'.comp _ _ _).f (x ⊗ₜ η.app a))
    exact C'.assoc _ _ _ _ (η.app a) x ((W.map b b').f g)
  app_r {a a'} b f x := by
    change (C'.comp _ _ _).f ((C'.comp _ _ _).f (x ⊗ₜ (V.map a a').f f) ⊗ₜ η.app a) =
      (C'.comp _ _ _).f ((C'.comp _ _ _).f (x ⊗ₜ η.app a') ⊗ₜ (U.map a a').f f)
    rw [C'.assoc, ← η.natural, ← C'.assoc]
  app_d a b x := by
    change (C'.comp _ _ _).f ((C'.Hom _ _).d x ⊗ₜ η.app a) =
      (C'.Hom _ _).d ((C'.comp _ _ _).f (x ⊗ₜ η.app a))
    rw [(C'.comp _ _ _).d_tmul, η.closed, tmul_zero, map_zero, add_zero]
  app_sgn a b x := by
    change (C'.comp _ _ _).f ((C'.Hom _ _).sgn x ⊗ₜ η.app a) =
      (C'.Hom _ _).sgn ((C'.comp _ _ _).f (x ⊗ₜ η.app a))
    rw [← (C'.comp _ _ _).sgn_apply (x ⊗ₜ η.app a)]
    change (C'.comp _ _ _).f ((C'.Hom _ _).sgn x ⊗ₜ η.app a) =
      (C'.comp _ _ _).f ((C'.Hom _ _).sgn x ⊗ₜ (C'.Hom _ _).sgn (η.app a))
    rw [GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a)]
  app_deg a b t x hx := by
    have h := (C'.comp (U.obj a) (V.obj a) (W.obj b)).tmul_mem_hPart hx (η.mem_hPart a)
    rwa [add_zero] at h

/-- Any strict natural transformation `η : StrictNatTrans U V` induces a canonical morphism of dg
bimodule coefficients from the diagonal bimodule `(Bimodule.diagonal C).toDGCoeff` to
`natDGCoeff U V`, sending `f : C(a, b)` to `V f ∘ η_a`. -/
def strictNatTransToDiagHom {C C' : DGCat k} {U V : DGFunctor C C'} (η : StrictNatTrans U V) :
    DGCoeff.Hom (Bimodule.diagonal C).toDGCoeff (natDGCoeff U V) where
  app a b := (comp₂ C'.toLin (U.obj a) (V.obj a) (V.obj b)).flip (η.app a) ∘ₗ (V.map a b).f
  app_l a {b b'} g x := by
    change (C'.comp _ _ _).f ((V.map a b').f ((C.comp a b b').f (g ⊗ₜ x)) ⊗ₜ η.app a) =
      (C'.comp _ _ _).f ((V.map b b').f g ⊗ₜ (C'.comp _ _ _).f ((V.map a b).f x ⊗ₜ η.app a))
    rw [V.map_comp, C'.assoc]
  app_r {a a'} b f x := by
    change (C'.comp _ _ _).f ((V.map a b).f ((C.comp a a' b).f (x ⊗ₜ f)) ⊗ₜ η.app a) =
      (C'.comp _ _ _).f ((C'.comp _ _ _).f ((V.map a' b).f x ⊗ₜ η.app a') ⊗ₜ (U.map a a').f f)
    rw [V.map_comp, C'.assoc, ← η.natural, ← C'.assoc]
  app_d a b x := by
    change (C'.comp _ _ _).f ((V.map a b).f ((C.Hom a b).d x) ⊗ₜ η.app a) =
      (C'.Hom _ _).d ((C'.comp _ _ _).f ((V.map a b).f x ⊗ₜ η.app a))
    rw [(C'.comp _ _ _).d_tmul, η.closed, tmul_zero, map_zero, add_zero, (V.map a b).comm_apply]
  app_sgn a b x := by
    change (C'.comp _ _ _).f ((V.map a b).f ((C.Hom a b).sgn x) ⊗ₜ η.app a) =
      (C'.Hom _ _).sgn ((C'.comp _ _ _).f ((V.map a b).f x ⊗ₜ η.app a))
    rw [← (C'.comp _ _ _).sgn_apply ((V.map a b).f x ⊗ₜ η.app a)]
    change (C'.comp _ _ _).f ((V.map a b).f ((C.Hom a b).sgn x) ⊗ₜ η.app a) =
      (C'.comp _ _ _).f ((C'.Hom _ _).sgn ((V.map a b).f x) ⊗ₜ (C'.Hom _ _).sgn (η.app a))
    rw [GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a), (V.map a b).sgn_apply]
  app_deg a b t x hx := by
    have h := (C'.comp (U.obj a) (V.obj a) (V.obj b)).tmul_mem_hPart
      ((V.map a b).map_mem_hPart hx) (η.mem_hPart a)
    rwa [add_zero] at h

/-- Functoriality of `strictNatTransPostCompHom` on the identity transformation. -/
theorem strictNatTransPostCompHom_id {C C' : DGCat k} (U V : DGFunctor C C') :
    strictNatTransPostCompHom U (strictNatTransId V) = DGCoeff.Hom.id (natDGCoeff U V) :=
  dgCoeffHom_ext fun a b => LinearMap.ext fun x => C'.id_comp (U.obj a) (V.obj b) x

/-- Functoriality of `strictNatTransPostCompHom` under vertical composition. -/
theorem strictNatTransPostCompHom_comp {C C' : DGCat k} (U : DGFunctor C C')
    {V W Z : DGFunctor C C'} (ζ : StrictNatTrans W Z) (θ : StrictNatTrans V W) :
    strictNatTransPostCompHom U (strictNatTransComp ζ θ) =
      (strictNatTransPostCompHom U ζ).comp (strictNatTransPostCompHom U θ) :=
  dgCoeffHom_ext fun a b => LinearMap.ext fun x =>
    C'.assoc (U.obj a) (V.obj b) (W.obj b) (Z.obj b) x (θ.app b) (ζ.app b)

/-- Functoriality of `strictNatTransPreCompHom` on the identity transformation. -/
theorem strictNatTransPreCompHom_id {C C' : DGCat k} (U W : DGFunctor C C') :
    strictNatTransPreCompHom W (strictNatTransId U) = DGCoeff.Hom.id (natDGCoeff U W) :=
  dgCoeffHom_ext fun a b => LinearMap.ext fun x => C'.comp_id (U.obj a) (W.obj b) x

/-- Contravariant functoriality of `strictNatTransPreCompHom` under vertical composition. -/
theorem strictNatTransPreCompHom_comp {C C' : DGCat k} {T U V : DGFunctor C C'}
    (W : DGFunctor C C') (θ : StrictNatTrans U V) (η : StrictNatTrans T U) :
    strictNatTransPreCompHom W (strictNatTransComp θ η) =
      (strictNatTransPreCompHom W η).comp (strictNatTransPreCompHom W θ) :=
  dgCoeffHom_ext fun a b => LinearMap.ext fun x =>
    (C'.assoc (T.obj a) (U.obj a) (V.obj a) (W.obj b) (η.app a) (θ.app a) x).symm

/-- Postcomposition and precomposition `DGCoeff.Hom`s commute strictly. -/
theorem strictNatTransPostComp_preComp_comm {C C' : DGCat k} {T U V W : DGFunctor C C'}
    (η : StrictNatTrans T U) (θ : StrictNatTrans V W) :
    (strictNatTransPostCompHom T θ).comp (strictNatTransPreCompHom V η) =
      (strictNatTransPreCompHom W η).comp (strictNatTransPostCompHom U θ) :=
  dgCoeffHom_ext fun a b => LinearMap.ext fun x =>
    (C'.assoc (T.obj a) (U.obj a) (V.obj b) (W.obj b) (η.app a) x (θ.app b)).symm

/-- Postcomposition acts on `StrictNatTrans.toTowerH0` by vertical composition of strict natural
transformations. -/
theorem strictNatTransPostCompHom_toTowerH0 {C C' : DGCat k} {U V W : DGFunctor C C'}
    (θ : StrictNatTrans V W) (η : StrictNatTrans U V) :
    (strictNatTransPostCompHom U θ).toTowerMap.cohomology 0 (StrictNatTrans.toTowerH0 η) =
      StrictNatTrans.toTowerH0 (strictNatTransComp θ η) :=
  (natDGCoeff U V).toTowerMap_col0H0 (strictNatTransPostCompHom U θ) η.mem_hPart η.closed
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a)) η.natural

/-- Precomposition acts on `StrictNatTrans.toTowerH0` by vertical composition of strict natural
transformations. -/
theorem strictNatTransPreCompHom_toTowerH0 {C C' : DGCat k} {U V W : DGFunctor C C'}
    (θ : StrictNatTrans V W) (η : StrictNatTrans U V) :
    (strictNatTransPreCompHom W η).toTowerMap.cohomology 0 (StrictNatTrans.toTowerH0 θ) =
      StrictNatTrans.toTowerH0 (strictNatTransComp θ η) :=
  (natDGCoeff V W).toTowerMap_col0H0 (strictNatTransPreCompHom W η) θ.mem_hPart θ.closed
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (θ.mem_hPart a)) θ.natural

/-- **Reconciliation of `StrictNatTrans.toTowerH0` and `Bimodule.Hom.diagonalToTowerH0`**:
pushing the canonical diagonal identity class along `strictNatTransToDiagHom η` produces
`StrictNatTrans.toTowerH0 η`. -/
theorem strictNatTransToDiagHom_diagonalToTowerH0 {C C' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) :
    (strictNatTransToDiagHom η).toTowerMap.cohomology 0
        (Bimodule.Hom.id (Bimodule.diagonal C)).diagonalToTowerH0 =
      StrictNatTrans.toTowerH0 η := by
  have h := (Bimodule.diagonal C).toDGCoeff.toTowerMap_col0H0 (strictNatTransToDiagHom η)
    (Bimodule.Hom.diagonal_mem (Bimodule.Hom.id (Bimodule.diagonal C)))
    (Bimodule.Hom.diagonal_d (Bimodule.Hom.id (Bimodule.diagonal C)))
    (fun a => GComplex.sgn_of_mem_hPart_zero _
      (Bimodule.Hom.diagonal_mem (Bimodule.Hom.id (Bimodule.diagonal C)) a))
    (Bimodule.Hom.diagonal_nat (Bimodule.Hom.id (Bimodule.diagonal C)))
  refine h.trans ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  funext s
  cases s with
  | zero =>
    funext a
    change (C'.comp _ _ _).f ((V.map a a).f (C.id a) ⊗ₜ η.app a) = η.app a
    rw [V.map_id, C'.id_comp]
  | succ s => rfl

/-- When a strict natural transformation `η : StrictNatTrans U V` has components of strict
bidegree `(0, 0)`, it upgrades to a strict bimodule morphism from the diagonal bimodule
`Bimodule.diagonal C` into `(Bimodule.ofFunctor U).restrictTarget V`. -/
def strictNatTransToBimoduleHom {C C' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) (hdeg : ∀ a, η.app a ∈ (C'.Hom (U.obj a) (V.obj a)).deg 0 0) :
    Bimodule.Hom (Bimodule.diagonal C) ((Bimodule.ofFunctor U).restrictTarget V) where
  app a b :=
    { f := (comp₂ C'.toLin (U.obj a) (V.obj a) (V.obj b)).flip (η.app a) ∘ₗ (V.map a b).f
      comm := LinearMap.ext fun x => by
        change (C'.comp _ _ _).f ((V.map a b).f ((C.Hom a b).d x) ⊗ₜ η.app a) =
          (C'.Hom _ _).d ((C'.comp _ _ _).f ((V.map a b).f x ⊗ₜ η.app a))
        rw [(C'.comp _ _ _).d_tmul, η.closed, tmul_zero, map_zero, add_zero, (V.map a b).comm_apply]
      deg_le := fun h q x hx => by
        have hmem := comp₂_mem_deg C' ((V.map a b).deg_le h q hx) (hdeg a)
        rw [add_zero, add_zero] at hmem
        exact hmem }
  natural_right a a' b x f := (strictNatTransToDiagHom η).app_r b f x
  natural_left a b b' g x := (strictNatTransToDiagHom η).app_l a g x

/-- The `DGCoeff.Hom` underlying `strictNatTransToBimoduleHom` is `strictNatTransToDiagHom`. -/
theorem strictNatTransToBimoduleHom_toDGCoeffHom {C C' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) (hdeg : ∀ a, η.app a ∈ (C'.Hom (U.obj a) (V.obj a)).deg 0 0) :
    (strictNatTransToBimoduleHom η hdeg).toDGCoeffHom = strictNatTransToDiagHom η := rfl

/-- For a bidegree-`(0, 0)` strict natural transformation, `Bimodule.Hom.diagonalToTowerH0` agrees
strictly with `StrictNatTrans.toTowerH0`. -/
theorem strictNatTransToBimoduleHom_diagonalToTowerH0 {C C' : DGCat k} {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) (hdeg : ∀ a, η.app a ∈ (C'.Hom (U.obj a) (V.obj a)).deg 0 0) :
    (strictNatTransToBimoduleHom η hdeg).diagonalToTowerH0 = StrictNatTrans.toTowerH0 η := by
  have h := Bimodule.Hom.toTowerMap_diagonalToTowerH0 (strictNatTransToBimoduleHom η hdeg)
    (Bimodule.Hom.id (Bimodule.diagonal C))
  rw [show (strictNatTransToBimoduleHom η hdeg).comp (Bimodule.Hom.id (Bimodule.diagonal C)) =
      strictNatTransToBimoduleHom η hdeg by cases η; rfl] at h
  rw [← h]
  exact strictNatTransToDiagHom_diagonalToTowerH0 η

/-! ### Full-subcategory restriction of strict dg bimodules -/

/-- The canonical full-subcategory inclusion dg functor `C.full ι → C`. -/
def fullInclFunctor (C : DGCat k) {I : Type} (ι : I → C.Obj) : DGFunctor (C.full ι) C where
  obj := ι
  map _ _ := GComplex.Hom.id _
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- Restrict a strict `C`-`C`-bimodule to the full dg subcategory `C.full ι`. -/
def bimoduleRestrictFull {C : DGCat k} (P : Bimodule C C) {I : Type} (ι : I → C.Obj) :
    Bimodule (C.full ι) (C.full ι) where
  right i := (fullInclFunctor C ι).restrictRight (P.right (ι i))
  act i j j' := P.act (ι i) (ι j) (ι j')
  id_act i j x := P.id_act (ι i) (ι j) x
  act_act i j j' j'' g h x := P.act_act (ι i) (ι j) (ι j') (ι j'') g h x
  commute a b d e g x f := P.commute (ι a) (ι b) (ι d) (ι e) g x f

/-- Restricting a strict dg bimodule to `C.full ι` commutes strictly with `Bimodule.toDGCoeff`. -/
theorem bimoduleRestrictFull_toDGCoeff {C : DGCat k} (P : Bimodule C C) {I : Type}
    (ι : I → C.Obj) :
    (bimoduleRestrictFull P ι).toDGCoeff = P.toDGCoeff.restrict ι := rfl

/-- Restrict a strict morphism of dg bimodules to the full dg subcategory `C.full ι`. -/
def bimoduleHomRestrictFull {C : DGCat k} {P Q : Bimodule C C} (Φ : Bimodule.Hom P Q)
    {I : Type} (ι : I → C.Obj) :
    Bimodule.Hom (bimoduleRestrictFull P ι) (bimoduleRestrictFull Q ι) where
  app i j := Φ.app (ι i) (ι j)
  natural_right a b d x f := Φ.natural_right (ι a) (ι b) (ι d) x f
  natural_left c d e g x := Φ.natural_left (ι c) (ι d) (ι e) g x

/-- Restrict a strict bimodule map out of the diagonal `Bimodule.diagonal C → P` to a strict
bimodule map `Bimodule.diagonal (C.full ι) → bimoduleRestrictFull P ι`. -/
def bimoduleDiagRestrictFull {C : DGCat k} {P : Bimodule C C}
    (Φ : Bimodule.Hom (Bimodule.diagonal C) P) {I : Type} (ι : I → C.Obj) :
    Bimodule.Hom (Bimodule.diagonal (C.full ι)) (bimoduleRestrictFull P ι) where
  app i j := Φ.app (ι i) (ι j)
  natural_right a b d x f := Φ.natural_right (ι a) (ι b) (ι d) x f
  natural_left c d e g x := Φ.natural_left (ι c) (ι d) (ι e) g x

/-- Restricting a strict bimodule morphism commutes strictly with `toDGCoeffHom`. -/
theorem bimoduleHomRestrictFull_toDGCoeffHom {C : DGCat k} {P Q : Bimodule C C}
    (Φ : Bimodule.Hom P Q) {I : Type} (ι : I → C.Obj) :
    (bimoduleHomRestrictFull Φ ι).toDGCoeffHom = Φ.toDGCoeffHom.restrict ι := rfl

/-- Restricting a strict bimodule morphism preserves identities. -/
theorem bimoduleHomRestrictFull_id {C : DGCat k} (P : Bimodule C C) {I : Type} (ι : I → C.Obj) :
    bimoduleHomRestrictFull (Bimodule.Hom.id P) ι =
      Bimodule.Hom.id (bimoduleRestrictFull P ι) := rfl

/-- Restricting a strict bimodule morphism preserves composition. -/
theorem bimoduleHomRestrictFull_comp {C : DGCat k} {P Q R : Bimodule C C}
    (Ψ : Bimodule.Hom Q R) (Φ : Bimodule.Hom P Q) {I : Type} (ι : I → C.Obj) :
    bimoduleHomRestrictFull (Ψ.comp Φ) ι =
      (bimoduleHomRestrictFull Ψ ι).comp (bimoduleHomRestrictFull Φ ι) := rfl

/-- Restriction to `C.full ι` commutes strictly with `Bimodule.Hom.diagonalToTowerH0`. -/
theorem restrictMap_diagonalToTowerH0 {C : DGCat k} {P : Bimodule C C} {I : Type}
    (Φ : Bimodule.Hom (Bimodule.diagonal C) P) (ι : I → C.Obj) :
    (P.toDGCoeff.restrictMap ι).cohomology 0 Φ.diagonalToTowerH0 =
      (bimoduleDiagRestrictFull Φ ι).diagonalToTowerH0 :=
  P.toDGCoeff.restrictMap_col0H0 ι (Bimodule.Hom.diagonal_mem Φ) (Bimodule.Hom.diagonal_d Φ)
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (Bimodule.Hom.diagonal_mem Φ a))
    (Bimodule.Hom.diagonal_nat Φ)

/-! ### Bundled packages: `DGBimoduleQuasiIsoPackage` and `LinearSourceComparisonPackage` -/

/-- Bundled dg-bimodule transformation-tower quasi-isomorphism package over an arbitrary dg
category `C` (Paper F l.299–311, 1328–1340; node K.0). -/
structure DGBimoduleQuasiIsoPackage {C : DGCat k} (P Q : Bimodule C C) where
  /-- The underlying strict bimodule morphism. -/
  hom : Bimodule.Hom P Q
  /-- Bijectivity of the induced map on transformation-tower cohomology in every degree. -/
  cohomologyBijective : ∀ n : ℤ, Function.Bijective (hom.toTowerMap.cohomology n)

namespace DGBimoduleQuasiIsoPackage

variable {C : DGCat k} {P Q R : Bimodule C C}

/-- Constructor over a field `K` from an objectwise quasi-isomorphism of strict dg bimodules
(over an arbitrary dg category `C`). -/
def ofField {K : Type} [Field K] {C : DGCat K} {P Q : Bimodule C C}
    (Φ : Bimodule.Hom P Q) (hΦ : ∀ a b, (Φ.app a b).QuasiIso) :
    DGBimoduleQuasiIsoPackage P Q where
  hom := Φ
  cohomologyBijective n := Φ.toTowerMap_cohomology_bijective_of_quasiIso hΦ n

/-- Constructor over any commutative ring `k` from an objectwise quasi-isomorphism over a linear
source `C.IsLinear` with projective arrow modules. -/
def ofLinear (hC : C.IsLinear) [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    (Φ : Bimodule.Hom P Q) (hΦ : ∀ a b, (Φ.app a b).QuasiIso) :
    DGBimoduleQuasiIsoPackage P Q where
  hom := Φ
  cohomologyBijective n := Φ.toTowerMap_cohomology_bijective_of_quasiIso_linear hC hΦ n

/-- Identity quasi-isomorphism package on any strict dg bimodule. -/
def id (P : Bimodule C C) : DGBimoduleQuasiIsoPackage P P where
  hom := Bimodule.Hom.id P
  cohomologyBijective n := by
    rw [Bimodule.Hom.toTowerMap_cohomology_id]
    exact Function.bijective_id

/-- Composition of dg-bimodule quasi-isomorphism packages. -/
def comp (Ψ : DGBimoduleQuasiIsoPackage Q R) (Φ : DGBimoduleQuasiIsoPackage P Q) :
    DGBimoduleQuasiIsoPackage P R where
  hom := Ψ.hom.comp Φ.hom
  cohomologyBijective n := by
    rw [Bimodule.Hom.toTowerMap_cohomology_comp]
    exact (Ψ.cohomologyBijective n).comp (Φ.cohomologyBijective n)

/-- Linear equivalence on transformation-tower cohomology in degree `n`. -/
def cohomologyEquiv (W : DGBimoduleQuasiIsoPackage P Q) (n : ℤ) :
    P.toDGCoeff.tower.Cohomology n ≃ₗ[k] Q.toDGCoeff.tower.Cohomology n :=
  LinearEquiv.ofBijective _ (W.cohomologyBijective n)

/-- Degree-`0` derived-transformation linear equivalence. -/
def h0Equiv (W : DGBimoduleQuasiIsoPackage P Q) :
    P.toDGCoeff.tower.H0 ≃ₗ[k] Q.toDGCoeff.tower.H0 :=
  W.cohomologyEquiv 0

@[simp] theorem cohomologyEquiv_apply (W : DGBimoduleQuasiIsoPackage P Q) (n : ℤ)
    (c : P.toDGCoeff.tower.Cohomology n) :
    W.cohomologyEquiv n c = W.hom.toTowerMap.cohomology n c := rfl

theorem cohomologyEquiv_id (P : Bimodule C C) (n : ℤ) :
    (DGBimoduleQuasiIsoPackage.id P).cohomologyEquiv n = LinearEquiv.refl k _ := by
  ext c
  change (Bimodule.Hom.id P).toTowerMap.cohomology n c = c
  rw [Bimodule.Hom.toTowerMap_cohomology_id]
  rfl

theorem cohomologyEquiv_comp (Ψ : DGBimoduleQuasiIsoPackage Q R)
    (Φ : DGBimoduleQuasiIsoPackage P Q) (n : ℤ) :
    (Ψ.comp Φ).cohomologyEquiv n = (Φ.cohomologyEquiv n).trans (Ψ.cohomologyEquiv n) := by
  ext c
  change (Ψ.hom.comp Φ.hom).toTowerMap.cohomology n c =
    Ψ.hom.toTowerMap.cohomology n (Φ.hom.toTowerMap.cohomology n c)
  rw [Bimodule.Hom.toTowerMap_cohomology_comp]
  rfl

/-- Naturality of `h0Equiv` on canonical diagonal classes `diagonalToTowerH0`. -/
theorem h0Equiv_diagonalToTowerH0 (W : DGBimoduleQuasiIsoPackage P Q)
    (Φ : Bimodule.Hom (Bimodule.diagonal C) P) :
    W.h0Equiv Φ.diagonalToTowerH0 = (W.hom.comp Φ).diagonalToTowerH0 :=
  Bimodule.Hom.toTowerMap_diagonalToTowerH0 W.hom Φ

/-- Naturality of `cohomologyEquiv` with respect to restriction to any full dg subcategory `ι`. -/
theorem restrict_comm {I : Type} (W : DGBimoduleQuasiIsoPackage P Q) (ι : I → C.Obj) (n : ℤ)
    (c : P.toDGCoeff.tower.Cohomology n) :
    (Q.toDGCoeff.restrictMap ι).cohomology n (W.cohomologyEquiv n c) =
      (bimoduleHomRestrictFull W.hom ι).toTowerMap.cohomology n
        ((P.toDGCoeff.restrictMap ι).cohomology n c) :=
  (LinearMap.congr_fun (W.hom.toTowerMap_cohomology_restrict ι n) c).symm

end DGBimoduleQuasiIsoPackage

/-- Bundled comparison package identifying the dg-source transformation tower of two dg functors
`U V : C → C'` with the linear-source Hochschild tower `(natCoeff hC U V).tower` when
`C.IsLinear` (`DGTower` + `DGBimodule` + `DGTowerMap`). -/
structure LinearSourceComparisonPackage {C C' : DGCat k} (U V : DGFunctor C C') : Prop where
  /-- Witness that all arrows of `C` are closed of homological degree `0`. -/
  isLinear : C.IsLinear

namespace LinearSourceComparisonPackage

variable {C C' : DGCat k} {U V : DGFunctor C C'}

/-- Canonical constructor from `hC : C.IsLinear`. -/
theorem ofIsLinear (hC : C.IsLinear) (U V : DGFunctor C C') :
    LinearSourceComparisonPackage U V :=
  ⟨hC⟩

/-- The underlying `DGLinCat.Degree0` certificate on `C.toDGLin`. -/
theorem degree0 (L : LinearSourceComparisonPackage U V) : C.toDGLin.Degree0 :=
  L.isLinear.degree0

/-- Linear equivalence on cohomology in every degree `n : ℤ`. -/
def cohomologyEquiv (L : LinearSourceComparisonPackage U V) (n : ℤ) :
    (natDGCoeff U V).tower.Cohomology n ≃ₗ[k] (natCoeff L.isLinear U V).tower.Cohomology n :=
  natCohomologyEquiv L.isLinear U V n

/-- Linear equivalence on `H^0` derived natural transformations. -/
def h0Equiv (L : LinearSourceComparisonPackage U V) :
    (natDGCoeff U V).tower.H0 ≃ₗ[k] (natCoeff L.isLinear U V).tower.H0 :=
  natH0Equiv L.isLinear U V

/-- Send a strict degree-`0` natural transformation directly to the linear-source `H^0`. -/
def strictNatTransToLinearH0 (L : LinearSourceComparisonPackage U V) :
    StrictNatTrans U V →ₗ[k] (natCoeff L.isLinear U V).tower.H0 :=
  L.h0Equiv.toLinearMap ∘ₗ StrictNatTrans.toTowerH0

/-- A strict natural transformation vanishes in `(natDGCoeff U V).tower.H0` if and only if its
image vanishes in the linear-source `(natCoeff hC U V).tower.H0`. -/
theorem strictNatTrans_eq_zero_iff (L : LinearSourceComparisonPackage U V)
    (η : StrictNatTrans U V) :
    StrictNatTrans.toTowerH0 η = 0 ↔ L.strictNatTransToLinearH0 η = 0 :=
  ⟨fun h => by
      rw [strictNatTransToLinearH0, LinearMap.comp_apply, h, map_zero],
    fun h => L.h0Equiv.injective (h.trans (LinearMap.map_zero L.h0Equiv.toLinearMap).symm)⟩

/-- Two strict natural transformations agree in `(natDGCoeff U V).tower.H0` if and only if they
agree in `(natCoeff hC U V).tower.H0`. -/
theorem strictNatTrans_eq_iff (L : LinearSourceComparisonPackage U V)
    (η θ : StrictNatTrans U V) :
    StrictNatTrans.toTowerH0 η = StrictNatTrans.toTowerH0 θ ↔
      L.strictNatTransToLinearH0 η = L.strictNatTransToLinearH0 θ :=
  ⟨fun h => congrArg L.h0Equiv h, fun h => L.h0Equiv.injective h⟩

/-- Restriction of a `LinearSourceComparisonPackage` to any full dg subcategory `C.full ι`. -/
theorem restrict {I : Type} (L : LinearSourceComparisonPackage U V) (ι : I → C.Obj) :
    LinearSourceComparisonPackage (U.restrict ι) (V.restrict ι) :=
  ⟨⟨fun i j f => L.isLinear.d_eq_zero (ι i) (ι j) f,
    fun i j f => L.isLinear.mem_hPart (ι i) (ι j) f⟩⟩

/-- Naturality of `cohomologyEquiv` with respect to postcomposition by a strict natural
transformation `θ : StrictNatTrans V W`. -/
theorem postComp_natural {W : DGFunctor C C'} (L₁ : LinearSourceComparisonPackage U V)
    (L₂ : LinearSourceComparisonPackage U W) (θ : StrictNatTrans V W) (n : ℤ)
    (c : (natDGCoeff U V).tower.Cohomology n) :
    L₂.cohomologyEquiv n ((strictNatTransPostCompHom U θ).toTowerMap.cohomology n c) =
      (dgCoeffHomToCoeffTowerMap (strictNatTransPostCompHom U θ) L₁.degree0).cohomology n
        (L₁.cohomologyEquiv n c) :=
  cohomologyEquiv_natural (strictNatTransPostCompHom U θ) L₁.degree0 n c

end LinearSourceComparisonPackage

end TowerBimodulePackage

/-! ## 2. DG Cones, Nilpotent Twisted Cones & DG Shifts Package -/

section ConeShiftPackage

open Finset Fam Morita DGLinCat

variable {k : Type} [CommRing k]

/-! ### Functoriality of `flat`, `twist`, and `regrade` on `DGCoeff.Hom` -/

/-- Flattening a morphism of dg bimodule coefficients to the flat source `C.flat`. -/
def dgCoeffHomFlat {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N) :
    DGCoeff.Hom M.flat N.flat where
  app := F.app
  app_l := F.app_l
  app_r := F.app_r
  app_d _ _ _ := map_zero _
  app_sgn := F.app_sgn
  app_deg _ _ _ _ _ := Submodule.mem_top

/-- Twisting a morphism of dg bimodule coefficients by a square-zero odd endomorphism `e`. -/
def dgCoeffHomTwist {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    {e : ∀ a, C.Hom a a} (he : IsTwist e) :
    DGCoeff.Hom (M.twist e he) (N.twist e he) where
  app := F.app
  app_l := F.app_l
  app_r := F.app_r
  app_d a b x := by
    change F.app a b (M.d a b x - (M.l a (e b) x - M.r b (e a) (M.sgn a b x))) =
      N.d a b (F.app a b x) - (N.l a (e b) (F.app a b x) - N.r b (e a) (N.sgn a b (F.app a b x)))
    rw [map_sub, map_sub, F.app_d, F.app_l, F.app_r, F.app_sgn]
  app_sgn := F.app_sgn
  app_deg := F.app_deg

/-- Regrading a morphism of dg bimodule coefficients along an objectwise shift `n : C.Obj → ℤ`. -/
def dgCoeffHomRegrade {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (n : C.Obj → ℤ) : DGCoeff.Hom (M.regrade n) (N.regrade n) where
  app := F.app
  app_l := F.app_l
  app_r := F.app_r
  app_d a b x := by
    change F.app a b (sgnZ k (n b) • M.d a b x) = sgnZ k (n b) • N.d a b (F.app a b x)
    rw [map_smul, F.app_d]
  app_sgn a b x := by
    change F.app a b ((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b x) =
      (sgnZ k (n a) * sgnZ k (n b)) • N.sgn a b (F.app a b x)
    rw [map_smul, F.app_sgn]
  app_deg a b t x hx := F.app_deg a b (t + n a - n b) x hx

/-- `twIter` commutes with `iterMap` induced by a `DGCoeff.Hom`. -/
theorem twIter_iterMap_dgCoeffHom {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (n : C.Obj → ℤ) (a : C.Obj) :
    ∀ s b (x : ((M.B a).iter s).X b),
      twIter n (N.sgn a) s b (iterMap (F.app a) s b x) =
        iterMap (F.app a) s b (twIter n (M.sgn a) s b x)
  | 0, b, x => by
    change sgnPow (n b) (N.sgn a b) (F.app a b x) = F.app a b (sgnPow (n b) (M.sgn a b) x)
    exact (sgnPow_comm (F.app a b) (fun y => F.app_sgn a b y) (n b) x).symm
  | s + 1, b, x => funext fun b' => LinearMap.ext fun f => by
    change twIter n (N.sgn a) s b'
        (sgnPow (n b + n b') (sgnIter (N.sgn a) s b')
          (iterMap (F.app a) s b' (x b' (sgnPow (n b) (C.sgn b b') f)))) =
      iterMap (F.app a) s b' (twIter n (M.sgn a) s b'
        (sgnPow (n b + n b') (sgnIter (M.sgn a) s b') (x b' (sgnPow (n b) (C.sgn b b') f))))
    rw [← twIter_iterMap_dgCoeffHom F n a s b']
    congr 1
    exact (sgnPow_comm (iterMap (F.app a) s b')
      (fun y => F.iterMap_sgnIter a s b' y) (n b + n b') _).symm

/-- The regrade isomorphism of towers `DGCoeff.regradeMap` is strictly natural with respect to
every `DGCoeff.Hom`. -/
theorem regradeMap_natural {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (n : C.Obj → ℤ) :
    (N.regradeMap n).comp F.toTowerMap =
      (dgCoeffHomRegrade F n).toTowerMap.comp (M.regradeMap n) :=
  Tower.Map.ext fun s => LinearMap.ext fun φ => funext fun a =>
    twIter_iterMap_dgCoeffHom F n a s a (φ a)

/-- The regrade linear equivalence on transformation-tower cohomology in every degree `m : ℤ`. -/
def regradeCohomologyEquiv {C : DGLinCat k} (M : DGCoeff C) (n : C.Obj → ℤ) (m : ℤ) :
    M.tower.Cohomology m ≃ₗ[k] (M.regrade n).tower.Cohomology m :=
  LinearEquiv.ofBijective _ (M.regradeMap_cohomology_bijective n m)

@[simp] theorem regradeCohomologyEquiv_apply {C : DGLinCat k} (M : DGCoeff C) (n : C.Obj → ℤ)
    (m : ℤ) (c : M.tower.Cohomology m) :
    regradeCohomologyEquiv M n m c = (M.regradeMap n).cohomology m c := rfl

/-- The inverse of `regradeCohomologyEquiv` is induced by `DGCoeff.regradeMapInv`. -/
theorem regradeCohomologyEquiv_symm_apply {C : DGLinCat k} (M : DGCoeff C) (n : C.Obj → ℤ)
    (m : ℤ) (c : (M.regrade n).tower.Cohomology m) :
    (regradeCohomologyEquiv M n m).symm c = (M.regradeMapInv n).cohomology m c := by
  apply (regradeCohomologyEquiv M n m).injective
  rw [LinearEquiv.apply_symm_apply, regradeCohomologyEquiv_apply]
  exact (Tower.Map.cohomology_leftInverse (M.regradeMapInv n) (M.regradeMap n)
    (fun s φ => M.regradeMap_f_f n s φ) m c).symm

/-- Naturality of `regradeCohomologyEquiv` under `DGCoeff.Hom`. -/
theorem regradeCohomologyEquiv_natural {C : DGLinCat k} {M N : DGCoeff C} (F : DGCoeff.Hom M N)
    (n : C.Obj → ℤ) (m : ℤ) (c : M.tower.Cohomology m) :
    regradeCohomologyEquiv N n m (F.toTowerMap.cohomology m c) =
      (dgCoeffHomRegrade F n).toTowerMap.cohomology m (regradeCohomologyEquiv M n m c) := by
  have h := LinearMap.congr_fun
    (congrArg (fun T => Tower.Map.cohomology T m) (regradeMap_natural F n)) c
  rw [Tower.Map.cohomology_comp, Tower.Map.cohomology_comp] at h
  exact h

/-- `regradeCohomologyEquiv` commutes strictly with restriction to any full subcategory `ι`. -/
theorem regradeCohomologyEquiv_restrict {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    (n : C.Obj → ℤ) (ι : I → C.Obj) (m : ℤ) (c : M.tower.Cohomology m) :
    regradeCohomologyEquiv (M.restrict ι) (n ∘ ι) m ((M.restrictMap ι).cohomology m c) =
      ((M.regrade n).restrictMap ι).cohomology m (regradeCohomologyEquiv M n m c) := by
  have hsq := Tower.Map.cohomology_eq
    (((M.restrict ι).regradeMap (n ∘ ι)).comp (M.restrictMap ι))
    (((M.regrade n).restrictMap ι).comp (M.regradeMap n))
    (fun s φ => funext fun i => (resIter_twIter n (M.B (ι i)) (M.sgn (ι i)) s i (φ (ι i))).symm) m
  have hc := LinearMap.congr_fun hsq c
  rw [Tower.Map.cohomology_comp, Tower.Map.cohomology_comp] at hc
  exact hc

/-! ### Strict commutation of twisting (`DGConeTwist`) and regrading (`DGShift`) -/

/-- The regraded twisting endomorphism `(-1)^{n a} e_a` on `C.regrade n`. -/
def regradeTwistArrow {C : DGLinCat k} (e : ∀ a, C.Hom a a) (n : C.Obj → ℤ) (a : C.Obj) :
    (C.regrade n).Hom a a :=
  sgnZ k (n a) • e a

/-- Regrading a twisting endomorphism along any shift `n` preserves `DGLinCat.IsTwist`. -/
theorem isTwist_regrade {C : DGLinCat k} {e : ∀ a, C.Hom a a} (he : IsTwist e) (n : C.Obj → ℤ) :
    IsTwist (C := C.regrade n) (regradeTwistArrow e n) where
  odd a := by
    have hev : Even (n a + n a) := ⟨n a, rfl⟩
    rw [regrade_odd_of_even (C := C) hev, regradeTwistArrow, map_smul, he.odd]
  deg a := by
    change sgnZ k (n a) • e a ∈ C.degH a a (1 + n a - n a)
    rw [add_sub_cancel_right]
    exact Submodule.smul_mem _ _ (he.deg a)
  dH a := by
    rw [regrade_dH_apply, regradeTwistArrow, map_smul, he.dH, smul_zero, smul_zero]
  sq a := by
    change C.comp a a a (sgnZ k (n a) • e a) (sgnZ k (n a) • e a) = 0
    simp only [map_smul, LinearMap.smul_apply, he.sq, smul_zero]

/-- On `C.regrade n`, the graded commutator `ad` of `regradeTwistArrow e n` equals
`(-1)^{n b} ad e`. -/
theorem ad_regradeTwistArrow {C : DGLinCat k} (e : ∀ a, C.Hom a a) (n : C.Obj → ℤ)
    {a b : C.Obj} (g : C.Hom a b) :
    ad (C := C.regrade n) (regradeTwistArrow e n) a b g =
      sgnZ k (n b) • ad e a b g := by
  rw [ad_apply, ad_apply, regrade_sgn_apply]
  change C.comp a b b (sgnZ k (n b) • e b) g -
      C.comp a a b ((sgnZ k (n a) * sgnZ k (n b)) • C.sgn a b g) (sgnZ k (n a) • e a) =
    sgnZ k (n b) • (C.comp a b b (e b) g - C.comp a a b (C.sgn a b g) (e a))
  simp only [map_smul, LinearMap.smul_apply, smul_smul, smul_sub]
  congr 2
  calc
    sgnZ k (n a) * (sgnZ k (n a) * sgnZ k (n b))
        = (sgnZ k (n a) * sgnZ k (n a)) * sgnZ k (n b) := by ring
    _ = sgnZ k (n b) := by rw [sgnZ_mul_self, one_mul]

/-- On `M.regrade n`, the twist action `lam` of `regradeTwistArrow e n` equals
`(-1)^{n b} M.lam e`. -/
theorem lam_regradeTwistArrow {C : DGLinCat k} (M : DGCoeff C) (e : ∀ a, C.Hom a a)
    (n : C.Obj → ℤ) {a b : C.Obj} (x : (M.B a).X b) :
    (M.regrade n).lam (C := C.regrade n) (regradeTwistArrow e n) a b x =
      sgnZ k (n b) • M.lam e a b x := by
  rw [DGCoeff.lam_apply, DGCoeff.lam_apply]
  change M.l a (sgnZ k (n b) • e b) x -
      M.r b (sgnZ k (n a) • e a) (((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b) x) =
    sgnZ k (n b) • (M.l a (e b) x - M.r b (e a) (M.sgn a b x))
  simp only [map_smul, LinearMap.smul_apply, smul_smul, smul_sub]
  congr 2
  calc
    sgnZ k (n a) * sgnZ k (n b) * sgnZ k (n a)
        = (sgnZ k (n a) * sgnZ k (n a)) * sgnZ k (n b) := by ring
    _ = sgnZ k (n b) := by rw [sgnZ_mul_self, one_mul]

/-- Twisting after regrading has the exact same arrow differential as regrading after twisting. -/
theorem regrade_twist_dH_eq {C : DGLinCat k} {e : ∀ a, C.Hom a a} (he : IsTwist e)
    (n : C.Obj → ℤ) (a b : C.Obj) (g : C.Hom a b) :
    ((C.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).dH a b g =
      ((C.twist e he).regrade n).dH a b g := by
  rw [twist_dH_apply, regrade_dH_apply, regrade_dH_apply, twist_dH_apply,
    ad_regradeTwistArrow, smul_sub]

/-- Twisting after regrading has the exact same bimodule differential as regrading after
twisting. -/
theorem regrade_twist_d_eq {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a} (he : IsTwist e)
    (n : C.Obj → ℤ) (a b : C.Obj) (x : (M.B a).X b) :
    ((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).d a b x =
      ((M.twist e he).regrade n).d a b x := by
  change sgnZ k (n b) • M.d a b x -
      (M.regrade n).lam (C := C.regrade n) (regradeTwistArrow e n) a b x =
    sgnZ k (n b) • (M.d a b x - M.lam e a b x)
  rw [lam_regradeTwistArrow, smul_sub]

/-- On iterated cochains, `dIter` for `((M.regrade n).twist ...)` and `((M.twist e he).regrade n)`
agree identically. -/
theorem dIter_regrade_twist {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a} (he : IsTwist e)
    (n : C.Obj → ℤ) (a : C.Obj) :
    ∀ s b (x : ((M.B a).iter s).X b),
      dIter (C := (C.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n))
          (((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).d a) s b x =
        dIter (C := (C.twist e he).regrade n) (((M.twist e he).regrade n).d a) s b x
  | 0, b, x => regrade_twist_d_eq M he n a b x
  | s + 1, b, x => funext fun b' => LinearMap.ext fun f => by
    rw [dIter_succ_apply, dIter_succ_apply, dIter_regrade_twist M he n a s b',
      regrade_twist_dH_eq he n b b' f]
    rfl

/-- The horizontal differential of `(M.regrade n)` agrees identically with that of
`((M.twist e he).regrade n)`. -/
theorem δ_regrade_eq_twist_regrade {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a}
    (he : IsTwist e) (n : C.Obj → ℤ) (s : ℕ) (φ : M.Col s) :
    (M.regrade n).δ s φ = ((M.twist e he).regrade n).δ s φ := by
  change (M.regrade n).δ0 s φ + (M.regrade n).δ1 s φ =
    ((M.twist e he).regrade n).δ0 s φ + ((M.twist e he).regrade n).δ1 s φ
  congr 1
  · funext a a'; ext f : 1
    change iterMap ((M.regrade n).rho ((C.regrade n).even a a' f)) s a' (φ a') +
        iterMap ((M.regrade n).rho ((C.regrade n).odd a a' f)) s a'
          (sgnIter (C := C.regrade n) ((M.regrade n).sgn a') s a' (φ a')) =
      iterMap (((M.twist e he).regrade n).rho (((C.twist e he).regrade n).even a a' f)) s a'
          (φ a') +
        iterMap (((M.twist e he).regrade n).rho (((C.twist e he).regrade n).odd a a' f)) s a'
          (sgnIter (C := (C.twist e he).regrade n) (((M.twist e he).regrade n).sgn a') s a'
            (φ a'))
    rw [sgnIter_regrade n (M.sgn a') (n a') s a',
      sgnIter_regrade (C := C.twist e he) n (M.sgn a') (n a') s a', sgnIter_twist he]
    rfl
  · funext a
    change (M.regrade n).Ds a s a (φ a) = ((M.twist e he).regrade n).Ds a s a (φ a)
    rw [DGCoeff.Ds_regrade, DGCoeff.Ds_regrade, DGCoeff.Ds_twist]

/-- Strict tower isomorphism identifying `((M.regrade n).twist _ _).tower` with
`((M.twist e he).regrade n).tower` (identity on columns). -/
def regradeTwistTowerMap {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a} (he : IsTwist e)
    (n : C.Obj → ℤ) :
    Tower.Map ((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).tower
      ((M.twist e he).regrade n).tower where
  f _ := LinearMap.id
  f_d s φ := funext fun a => dIter_regrade_twist M he n a s a (φ a)
  f_δ s φ := by
    change ((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).δ s φ =
      ((M.twist e he).regrade n).δ s φ
    rw [DGCoeff.δ_twist]
    exact δ_regrade_eq_twist_regrade M he n s φ
  f_deg s t φ hφ a := by
    have h1 := (mem_iterDeg_twist (C := C.regrade n) (isTwist_regrade he n)
      (fun b u => M.deg a b (u + n a - n b)) s a t (φ a)).mp (hφ a)
    exact (mem_iterDeg_regrade (C := C.twist e he) n (M.deg a) (n a) s a t (φ a)).mpr
      ((mem_iterDeg_twist he (M.deg a) s a _ (φ a)).mpr
        ((mem_iterDeg_regrade n (M.deg a) (n a) s a t (φ a)).mp h1))

/-- Inverse tower isomorphism
`((M.twist e he).regrade n).tower → ((M.regrade n).twist _ _).tower`. -/
def regradeTwistTowerMapInv {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a}
    (he : IsTwist e) (n : C.Obj → ℤ) :
    Tower.Map ((M.twist e he).regrade n).tower
      ((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).tower where
  f _ := LinearMap.id
  f_d s φ := funext fun a => (dIter_regrade_twist M he n a s a (φ a)).symm
  f_δ s φ := by
    change ((M.twist e he).regrade n).δ s φ =
      ((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).δ s φ
    rw [DGCoeff.δ_twist]
    exact (δ_regrade_eq_twist_regrade M he n s φ).symm
  f_deg s t φ hφ a := by
    have h1 := (mem_iterDeg_regrade (C := C.twist e he) n (M.deg a) (n a) s a t (φ a)).mp (hφ a)
    have h2 := (mem_iterDeg_twist he (M.deg a) s a _ (φ a)).mp h1
    exact (mem_iterDeg_twist (C := C.regrade n) (isTwist_regrade he n)
      (fun b u => M.deg a b (u + n a - n b)) s a t (φ a)).mpr
      ((mem_iterDeg_regrade n (M.deg a) (n a) s a t (φ a)).mpr h2)

/-- **Strict commutation of twisting and regrading on cohomology**:
`((M.regrade n).twist ...).tower.Cohomology m ≃ₗ[k]
((M.twist e he).regrade n).tower.Cohomology m`. -/
def regradeTwistCohomologyEquiv {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a}
    (he : IsTwist e) (n : C.Obj → ℤ) (m : ℤ) :
    ((M.regrade n).twist (regradeTwistArrow e n) (isTwist_regrade he n)).tower.Cohomology m ≃ₗ[k]
      ((M.twist e he).regrade n).tower.Cohomology m where
  __ := (regradeTwistTowerMap M he n).cohomology m
  invFun := (regradeTwistTowerMapInv M he n).cohomology m
  left_inv := Tower.Map.cohomology_leftInverse (regradeTwistTowerMap M he n)
    (regradeTwistTowerMapInv M he n) (fun _ _ => rfl) m
  right_inv := Tower.Map.cohomology_leftInverse (regradeTwistTowerMapInv M he n)
    (regradeTwistTowerMap M he n) (fun _ _ => rfl) m

/-- Regrading cone data along a shift `n : C.Obj → ℤ` that takes a constant value `m` on the cone
diagram `{x, y, c}` produces cone data in `C.regrade n` with twisting arrow `(-1)^m f`. -/
def coneRegrade {C : DGLinCat k} {u : C.toLinCat.Units} {x y c : C.Obj} (H : C.Cone u x y c)
    (n : C.Obj → ℤ) {m : ℤ} (hx : n x = m) (hy : n y = m) (hc : n c = m) :
    (C.regrade n).Cone u x y c where
  f := sgnZ k m • H.f
  ix := H.ix
  iy := H.iy
  px := H.px
  py := H.py
  f_dH := by rw [regrade_dH_apply, map_smul, H.f_dH, smul_zero, smul_zero]
  f_odd := by
    have hev : Even (n x + n y) := by rw [hx, hy]; exact ⟨m, rfl⟩
    rw [regrade_odd_of_even hev, map_smul, H.f_odd]
  f_deg := by
    change sgnZ k m • H.f ∈ C.degH x y (1 + n x - n y)
    rw [hx, hy, add_sub_cancel_right]
    exact Submodule.smul_mem _ _ H.f_deg
  ix_odd := by
    have hev : Even (n x + n c) := by rw [hx, hc]; exact ⟨m, rfl⟩
    rw [regrade_odd_of_even hev, H.ix_odd]
  iy_odd := by
    have hev : Even (n y + n c) := by rw [hy, hc]; exact ⟨m, rfl⟩
    rw [regrade_odd_of_even hev, H.iy_odd]
  px_odd := by
    have hev : Even (n c + n x) := by rw [hc, hx]; exact ⟨m, rfl⟩
    rw [regrade_odd_of_even hev, H.px_odd]
  py_odd := by
    have hev : Even (n c + n y) := by rw [hc, hy]; exact ⟨m, rfl⟩
    rw [regrade_odd_of_even hev, H.py_odd]
  ix_deg := by
    change H.ix ∈ C.degH x c (0 + n x - n c)
    rw [hx, hc, zero_add, sub_self]; exact H.ix_deg
  iy_deg := by
    change H.iy ∈ C.degH y c (0 + n y - n c)
    rw [hy, hc, zero_add, sub_self]; exact H.iy_deg
  px_deg := by
    change H.px ∈ C.degH c x (0 + n c - n x)
    rw [hc, hx, zero_add, sub_self]; exact H.px_deg
  py_deg := by
    change H.py ∈ C.degH c y (0 + n c - n y)
    rw [hc, hy, zero_add, sub_self]; exact H.py_deg
  px_ix := H.px_ix
  py_iy := H.py_iy
  px_iy := H.px_iy
  py_ix := H.py_ix
  sum := H.sum
  ix_dH := by
    rw [regrade_dH_apply, hc, H.ix_dH]
    change sgnZ k m • C.comp x y c H.iy H.f = C.comp x y c H.iy (sgnZ k m • H.f)
    rw [map_smul]
  iy_dH := by rw [regrade_dH_apply, H.iy_dH, smul_zero]
  px_dH := by rw [regrade_dH_apply, H.px_dH, smul_zero]
  py_dH := by
    rw [regrade_dH_apply, hy, H.py_dH, smul_neg]
    change -(sgnZ k m • C.comp c x y H.f H.px) = -C.comp c x y (sgnZ k m • H.f) H.px
    rw [map_smul, LinearMap.smul_apply]

/-! ### Shift-free cone bridge and iterated label-filtration bounds -/

/-- **Shift-free cone bridge**: given a closed even degree-`0` arrow `g : x → y` and a closed odd
degree-`1` shift arrow `α : x' → x` (modeling `x' ≅ x[1]`), the composite `g ∘ α : x' → y` is a
closed odd arrow of degree `1`, ready to serve as the twisting arrow of a `DGLinCat.Cone`. -/
theorem shiftedConeArrow_props {C : DGLinCat k} {x' x y : C.Obj}
    (g : C.Hom x y) (hg_dH : C.dH x y g = 0) (hg_odd : C.odd x y g = 0)
    (hg_deg : g ∈ C.degH x y 0)
    (α : C.Hom x' x) (hα_dH : C.dH x' x α = 0) (hα_odd : C.odd x' x α = α)
    (hα_deg : α ∈ C.degH x' x 1) :
    C.dH x' y (C.comp x' x y g α) = 0 ∧
      C.odd x' y (C.comp x' x y g α) = C.comp x' x y g α ∧
      C.comp x' x y g α ∈ C.degH x' y 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [C.dH_comp', hg_dH, hα_dH, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  · rw [odd_comp_left hg_odd, hα_odd]
  · simpa only [zero_add] using C.comp_deg x' x y 1 0 g hg_deg α hα_deg

/-- Iterated image of the label-filtration submodule `M.ysub H r` under `m` steps of the cone
perturbation `htpyCol ∘ coneDefect`. -/
def conePertSub {C : DGLinCat k} {I : Type} (M : DGCoeff C) {u : C.toLinCat.Units}
    {ι : I → C.Obj} {c : C.Obj} {i₁ i₂ : I} (H : C.Cone u (ι i₁) (ι i₂) c) (r : ℕ) :
    ℕ → ∀ s, Submodule k ((M.restrict (Cone.obj c ι)).Col s)
  | 0, s => M.ysub H r s
  | m + 1, s =>
    (conePertSub M H r m (s + 1)).map
      ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption s ∘ₗ M.coneDefect H (s + 1))

/-- Iterated filtration bound for the cone perturbation: `m` steps of `htpyCol ∘ coneDefect` raise
the label filtration `DGCoeff.ysub` by at least `m`. -/
theorem conePertSub_le_ysub {C : DGLinCat k} {I : Type} (M : DGCoeff C) {u : C.toLinCat.Units}
    {ι : I → C.Obj} {c : C.Obj} {i₁ i₂ : I} (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u) :
    ∀ m r s, conePertSub M H r m s ≤ M.ysub H (r + m) s
  | 0, _, _ => le_rfl
  | m + 1, r, s => by
    refine Submodule.map_le_iff_le_comap.2 fun φ hφ => ?_
    have hprev := conePertSub_le_ysub M H hu m r (s + 1) hφ
    have hdef := M.coneDefect_ysub H _ hprev
    have hht := M.htpyCol_ysub H hu _ hdef
    rw [Nat.add_assoc] at hht
    exact hht

/-- Monotonicity of `Tower.pertImage`: once `pertImage h L N s = ⊥`, it vanishes for every
`N' ≥ N` as well (uniform nilpotency tail). -/
theorem pertImage_eq_bot_of_le {T : Tower k} (h : ∀ s, T.E (s + 1) →ₗ[k] T.E s)
    (L : ∀ s, T.E s →ₗ[k] T.E s) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ s, T.pertImage h L m₂ s ≤ T.pertImage h L m₁ s
  | 0, _, _, _ => le_top
  | _ + 1, _ + 1, hm, s =>
      Submodule.map_mono (pertImage_eq_bot_of_le h L (Nat.le_of_succ_le_succ hm) (s + 1))

/-- Explicit uniform nilpotency tail for the cone perturbation: `(h L)^N` vanishes into column `s`
for every `N ≥ 2 * s + 3`. -/
theorem cone_pertImage_eq_bot_of_ge {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} {ι : I → C.Obj} {c : C.Obj} {i₁ i₂ : I}
    (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u) (s : ℕ) {N : ℕ} (hN : 2 * s + 3 ≤ N) :
    (M.restrict (Cone.obj c ι)).tower.pertImage
      ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption) (M.coneDefect H) N s = ⊥ := by
  have hbase :
      (M.restrict (Cone.obj c ι)).tower.pertImage
        ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption)
        (M.coneDefect H) (2 * s + 3) s = ⊥ :=
    eq_bot_iff.2 fun φ hφ =>
      (Submodule.mem_bot k).2 (M.ysub_eq_zero H hu s φ (M.pertImage_le_ysub H hu _ s hφ))
  exact eq_bot_iff.2 ((pertImage_eq_bot_of_le _ _ hN s).trans (le_of_eq hbase))

/-! ### Bundled packages: `DGConeNilPackage`, `DGShiftMoritaPackage`, `DGOddRetractPackage` -/

/-- Bundled nilpotent twisted-cone Morita-invariance package unifying `DGCone`, `DGConeTwist`,
and `DGConeNil` for a unital `DGCoeff` and a cone `c` of `f : ι i₁ → ι i₂`. -/
structure DGConeNilPackage {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (ι : I → C.Obj) (i₁ i₂ : I) (c : C.Obj) where
  /-- The underlying cone data `c = Cone(f : ι i₁ → ι i₂)`. -/
  cone : C.Cone u (ι i₁) (ι i₂) c
  /-- Unitality of `M`. -/
  unital : M.Unital u
  /-- All identities of `C` lie in degree `0`. -/
  oneDeg : ∀ a, u.one a ∈ C.degH a a 0

namespace DGConeNilPackage

variable {C : DGLinCat k} {I : Type} {M : DGCoeff C} {u : C.toLinCat.Units}
  {ι : I → C.Obj} {i₁ i₂ : I} {c : C.Obj}

/-- Canonical constructor from cone data, unitality, and degree-`0` identities. -/
def build (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) :
    DGConeNilPackage (u := u) M ι i₁ i₂ c where
  cone := H
  unital := hu
  oneDeg := hone

/-- Constructor for a strict dg bimodule over a dg category `C`. -/
def ofBimodule {C : DGCat k} (P : Bimodule C C) {ι : I → C.Obj} {i₁ i₂ : I} {c : C.Obj}
    (H : C.toDGLin.Cone C.units (ι i₁) (ι i₂) c) :
    DGConeNilPackage (u := C.units) P.toDGCoeff ι i₁ i₂ c where
  cone := H
  unital := P.toDGCoeff_unital
  oneDeg := C.units_one_mem

/-- The cone twisting arrow `iy ∘ f ∘ px` is a valid `IsTwist` datum. -/
theorem isTwist (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) :
    IsTwist (C := C.full (Cone.obj c ι)) P.cone.twistArrow :=
  P.cone.isTwist

/-- After twisting by `iy ∘ f ∘ px`, the cone splitting is closed of degree `0`. -/
theorem twistedSplitClosed (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) :
    SplitClosed (C := (C.full (Cone.obj c ι)).twist P.cone.twistArrow P.cone.isTwist)
      P.cone.splitOption :=
  P.cone.splitClosed P.oneDeg

/-- Horizontal homotopy on column `s + 1` of the untwisted cone tower. -/
theorem horizontalHtpy (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) (s : ℕ)
    (φ : (M.restrict (Cone.obj c ι)).Col (s + 1)) :
    (M.restrict (Cone.obj c ι)).δ s ((M.restrict (Cone.obj c ι)).htpyCol P.cone.splitOption s φ) +
        (M.restrict (Cone.obj c ι)).htpyCol P.cone.splitOption (s + 1)
          ((M.restrict (Cone.obj c ι)).δ (s + 1) φ) =
      φ - (M.restrict (Cone.obj c ι)).extCol P.cone.splitOption (s + 1)
        (((M.restrict (Cone.obj c ι)).restrictMap some).f (s + 1) φ) :=
  DGCoeff.coneHtpy_δ P.cone P.unital s φ

/-- Restriction after extension through the cone splitting is the identity on every column. -/
theorem restrictAfterExt (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) (s : ℕ)
    (ψ : ((M.restrict (Cone.obj c ι)).restrict some).Col s) :
    ((M.restrict (Cone.obj c ι)).restrictMap some).f s
      ((M.restrict (Cone.obj c ι)).extCol P.cone.splitOption s ψ) = ψ :=
  DGCoeff.restrict_extCol_cone P.cone P.unital s ψ

/-- Explicit nilpotency bound `2 * s + 3` for the cone perturbation on column `s`. -/
theorem nilpotencyBound (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) (s : ℕ) {N : ℕ}
    (hN : 2 * s + 3 ≤ N) :
    (M.restrict (Cone.obj c ι)).tower.pertImage
      ((M.restrict (Cone.obj c ι)).htpyCol P.cone.splitOption) (M.coneDefect P.cone) N s = ⊥ :=
  cone_pertImage_eq_bot_of_ge M P.cone P.unital s hN

/-- **Cone Morita equivalence** in every degree `n : ℤ`: removing the cone `c` from `Cone.obj c ι`
induces a linear equivalence on transformation-tower cohomology. -/
def cohomologyEquiv (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) (n : ℤ) :
    (M.restrict (Cone.obj c ι)).tower.Cohomology n ≃ₗ[k] (M.restrict ι).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (DGCoeff.cone_cohomology_bijective P.cone P.unital P.oneDeg n)

@[simp] theorem cohomologyEquiv_apply (P : DGConeNilPackage (u := u) M ι i₁ i₂ c) (n : ℤ)
    (x : (M.restrict (Cone.obj c ι)).tower.Cohomology n) :
    P.cohomologyEquiv n x = ((M.restrict (Cone.obj c ι)).restrictMap some).cohomology n x := rfl

/-- Naturality of the cone Morita equivalence with respect to any `DGCoeff.Hom F : M → N`. -/
theorem natural_of_hom {N : DGCoeff C} (P : DGConeNilPackage (u := u) M ι i₁ i₂ c)
    (Q : DGConeNilPackage (u := u) N ι i₁ i₂ c) (F : DGCoeff.Hom M N) (n : ℤ)
    (x : (M.restrict (Cone.obj c ι)).tower.Cohomology n) :
    Q.cohomologyEquiv n ((F.restrict (Cone.obj c ι)).toTowerMap.cohomology n x) =
      (F.restrict ι).toTowerMap.cohomology n (P.cohomologyEquiv n x) :=
  (LinearMap.congr_fun
    ((F.restrict (Cone.obj c ι)).restrictMap_comp_toTowerMap_cohomology some n) x).symm

end DGConeNilPackage

/-- Bundled shifted-splitting Morita-invariance package unifying `DGShift` with `DGTower` and
`DGTowerMap`. -/
structure DGShiftMoritaPackage {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (ι : I → C.Obj) where
  /-- The objectwise shift function `n : C.Obj → ℤ`. -/
  shift : C.Obj → ℤ
  /-- The family of splittings of all objects over `ι`. -/
  split : ∀ a, Split u ι a
  /-- Unitality of `M`. -/
  unital : M.Unital u
  /-- Homogeneous shifted-splitting condition. -/
  splitShift : SplitShift shift split

namespace DGShiftMoritaPackage

variable {C : DGLinCat k} {I : Type} {M : DGCoeff C} {u : C.toLinCat.Units} {ι : I → C.Obj}

/-- The shifted splittings become closed, even, and degree `0` in `C.regrade P.shift`. -/
theorem regradedSplitClosed (P : DGShiftMoritaPackage (u := u) M ι) :
    SplitClosed (C := C.regrade P.shift) P.split :=
  P.splitShift.regrade

/-- Linear equivalence on cohomology induced by restriction to `ι` via shifted splittings. -/
def restrictEquiv (P : DGShiftMoritaPackage (u := u) M ι) (m : ℤ) :
    M.tower.Cohomology m ≃ₗ[k] (M.restrict ι).tower.Cohomology m :=
  LinearEquiv.ofBijective _
    (M.restrictMap_cohomology_bijective_shift P.shift P.split P.unital P.splitShift m)

@[simp] theorem restrictEquiv_apply (P : DGShiftMoritaPackage (u := u) M ι) (m : ℤ)
    (c : M.tower.Cohomology m) :
    P.restrictEquiv m c = (M.restrictMap ι).cohomology m c := rfl

/-- The regraded restriction equivalence on `M.regrade P.shift`. -/
def regradedRestrictEquiv (P : DGShiftMoritaPackage (u := u) M ι) (m : ℤ) :
    (M.regrade P.shift).tower.Cohomology m ≃ₗ[k]
      ((M.regrade P.shift).restrict ι).tower.Cohomology m :=
  LinearEquiv.ofBijective _
    ((M.regrade P.shift).restrictMap_cohomology_bijective P.split
      (P.unital.regrade P.shift) P.regradedSplitClosed m)

/-- Commutative square relating `restrictEquiv` on `M` with `regradedRestrictEquiv` on
`M.regrade P.shift` via `regradeCohomologyEquiv`. -/
theorem commutes_with_regrade (P : DGShiftMoritaPackage (u := u) M ι) (m : ℤ)
    (c : M.tower.Cohomology m) :
    regradeCohomologyEquiv (M.restrict ι) (P.shift ∘ ι) m (P.restrictEquiv m c) =
      P.regradedRestrictEquiv m (regradeCohomologyEquiv M P.shift m c) :=
  regradeCohomologyEquiv_restrict M P.shift ι m c

/-- Naturality of `restrictEquiv` with respect to any `DGCoeff.Hom F : M → N`. -/
theorem natural_of_hom {N : DGCoeff C} (P : DGShiftMoritaPackage (u := u) M ι)
    (Q : DGShiftMoritaPackage (u := u) N ι) (F : DGCoeff.Hom M N) (m : ℤ)
    (c : M.tower.Cohomology m) :
    Q.restrictEquiv m (F.toTowerMap.cohomology m c) =
      (F.restrict ι).toTowerMap.cohomology m (P.restrictEquiv m c) :=
  (LinearMap.congr_fun (F.restrictMap_comp_toTowerMap_cohomology ι m) c).symm

end DGShiftMoritaPackage

/-- Bundled odd-retract Morita-invariance package (`DGShift`) for adding an object `x` retracted
onto a generator `ι i0` via closed odd arrows of odd degrees `d` and `-d`. -/
structure DGOddRetractPackage {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (ι : I → C.Obj) (x : C.Obj) where
  /-- Index of the target generator. -/
  genIdx : I
  /-- The odd shift degree `d`. -/
  deg : ℤ
  /-- Proof that `d` is odd. -/
  degOdd : Odd deg
  /-- The inclusion-like retraction arrow `α : x → ι genIdx` of degree `d`. -/
  α : C.Hom x (ι genIdx)
  /-- The projection-like section arrow `β : ι genIdx → x` of degree `-d`. -/
  β : C.Hom (ι genIdx) x
  /-- Retraction identity `β ∘ α = 1_x`. -/
  comp_eq_one : C.comp _ _ _ β α = u.one x
  /-- `α` is closed. -/
  α_dH : C.dH _ _ α = 0
  /-- `β` is closed. -/
  β_dH : C.dH _ _ β = 0
  /-- `α` is odd. -/
  α_odd : C.odd _ _ α = α
  /-- `β` is odd. -/
  β_odd : C.odd _ _ β = β
  /-- `α` has degree `d`. -/
  α_deg : α ∈ C.degH _ _ deg
  /-- `β` has degree `-d`. -/
  β_deg : β ∈ C.degH _ _ (-deg)
  /-- Unitality of `M`. -/
  unital : M.Unital u
  /-- Generator identities lie in degree `0`. -/
  oneDeg : ∀ i, u.one (ι i) ∈ C.degH _ _ 0

namespace DGOddRetractPackage

variable {C : DGLinCat k} {I : Type} {M : DGCoeff C} {u : C.toLinCat.Units}
  {ι : I → C.Obj} {x : C.Obj}

/-- Extract the underlying `DGShiftMoritaPackage` on `C.full (Cone.obj x ι)`. -/
def toShiftPackage (P : DGOddRetractPackage (u := u) M ι x) :
    DGShiftMoritaPackage (u := u.full (Cone.obj x ι)) (M.restrict (Cone.obj x ι)) some where
  shift := oddRetractShift P.deg
  split := oddRetractSplit P.α P.β P.comp_eq_one
  unital := P.unital.restrict
  splitShift := oddRetractSplit_shift P.degOdd P.α P.β P.comp_eq_one P.α_dH P.β_dH
    P.α_odd P.β_odd P.α_deg P.β_deg P.oneDeg

/-- **Odd-retract Morita equivalence** in every degree `m : ℤ`: removing the odd retract `x`
induces a linear equivalence on transformation-tower cohomology. -/
def cohomologyEquiv (P : DGOddRetractPackage (u := u) M ι x) (m : ℤ) :
    (M.restrict (Cone.obj x ι)).tower.Cohomology m ≃ₗ[k] (M.restrict ι).tower.Cohomology m :=
  LinearEquiv.ofBijective _
    (M.restrictMap_cohomology_bijective_oddRetract P.unital P.degOdd P.α P.β P.comp_eq_one
      P.α_dH P.β_dH P.α_odd P.β_odd P.α_deg P.β_deg P.oneDeg m)

@[simp] theorem cohomologyEquiv_apply (P : DGOddRetractPackage (u := u) M ι x) (m : ℤ)
    (c : (M.restrict (Cone.obj x ι)).tower.Cohomology m) :
    P.cohomologyEquiv m c = ((M.restrict (Cone.obj x ι)).restrictMap some).cohomology m c := rfl

/-- The odd retract `x` lies in `DGLinCat.InHull u ι`. -/
theorem mem_inHull (P : DGOddRetractPackage (u := u) M ι x) : InHull u ι x :=
  InHull.oddRetract P.degOdd P.α P.β P.comp_eq_one P.α_dH P.β_dH P.α_odd P.β_odd
    P.α_deg P.β_deg (InHull.gen P.genIdx)

end DGOddRetractPackage

end ConeShiftPackage

/-! ## 3. DG Hull Closure, Cone, Shift, Exactness & Infinity-Tower Package -/

section HullExactInfPackage

open DGCat GComplex DGLinCat

variable {k : Type} [CommRing k]

/-! ### Closure-operator algebra of `DGLinCat.InHull` and `HullFunctor` -/

/-- Monotonicity of `DGLinCat.InHull`: if every object of `ι` appears in `κ`, then the perfect
hull of `ι` is contained in the perfect hull of `κ`. -/
theorem inHull_mono {C : DGLinCat k} {u : C.toLinCat.Units} {I J : Type}
    {ι : I → C.Obj} {κ : J → C.Obj} (h : ∀ i, ∃ j, κ j = ι i) {x : C.Obj}
    (hx : InHull u ι x) : InHull u κ x :=
  hx.trans fun i => by
    obtain ⟨j, hj⟩ := h i
    rw [← hj]
    exact InHull.gen j

/-- **Idempotence of the perfect hull**: the perfect hull of `{x | InHull u ι x}` equals
`InHull u ι`. -/
theorem inHull_idempotent {C : DGLinCat k} {u : C.toLinCat.Units} {I : Type}
    {ι : I → C.Obj} {y : C.Obj} :
    InHull u (Subtype.val : {x : C.Obj // InHull u ι x} → C.Obj) y ↔ InHull u ι y :=
  ⟨fun hy => hy.trans fun x => x.property,
    fun hy => hy.trans fun i =>
      InHull.gen (ι := (Subtype.val : {x : C.Obj // InHull u ι x} → C.Obj))
        ⟨ι i, InHull.gen i⟩⟩

/-- A single closed even degree-`0` retract of a hull object lies in `InHull u ι`. -/
theorem inHull_evenRetract {C : DGLinCat k} {u : C.toLinCat.Units} {I : Type} {ι : I → C.Obj}
    {x z : C.Obj} (α : C.Hom x z) (β : C.Hom z x) (hβα : C.comp x z x β α = u.one x)
    (hα : C.dH x z α = 0) (hβ : C.dH z x β = 0) (hαo : C.odd x z α = 0) (hβo : C.odd z x β = 0)
    (hαd : α ∈ C.degH x z 0) (hβd : β ∈ C.degH z x 0) (hz : InHull u ι z) :
    InHull u ι x := by
  let S : Split u (fun _ : Unit => z) x :=
    { J := Unit
      g := fun _ => ()
      i := fun _ => α
      p := fun _ => β
      sum := by rw [Fintype.sum_unique]; exact hβα }
  have hS : SplitClosedAt S :=
    ⟨fun _ => hα, fun _ => hαo, fun _ => hαd, fun _ => hβ, fun _ => hβo, fun _ => hβd⟩
  exact InHull.split S hS (fun _ => hz)

/-- A closed even degree-`0` binary direct sum of two hull objects lies in `InHull u ι`. -/
theorem inHull_binarySum {C : DGLinCat k} {u : C.toLinCat.Units} {I : Type} {ι : I → C.Obj}
    {x y z : C.Obj} (ix : C.Hom x z) (iy : C.Hom y z) (px : C.Hom z x) (py : C.Hom z y)
    (hsum : C.comp z x z ix px + C.comp z y z iy py = u.one z)
    (hix : C.dH x z ix = 0) (hiy : C.dH y z iy = 0) (hpx : C.dH z x px = 0)
    (hpy : C.dH z y py = 0) (hixo : C.odd x z ix = 0) (hiyo : C.odd y z iy = 0)
    (hpxo : C.odd z x px = 0) (hpyo : C.odd z y py = 0) (hixd : ix ∈ C.degH x z 0)
    (hiyd : iy ∈ C.degH y z 0) (hpxd : px ∈ C.degH z x 0) (hpyd : py ∈ C.degH z y 0)
    (hx : InHull u ι x) (hy : InHull u ι y) :
    InHull u ι z := by
  let g : Bool → C.Obj := fun b => bif b then x else y
  let S : Split u g z :=
    { J := Bool
      g := id
      i := fun b => Bool.rec (motive := fun b => C.Hom z (g b)) py px b
      p := fun b => Bool.rec (motive := fun b => C.Hom (g b) z) iy ix b
      sum := by rw [Fintype.sum_bool]; exact hsum }
  have hS : SplitClosedAt S :=
    ⟨fun b => by cases b; exacts [hpy, hpx],
      fun b => by cases b; exacts [hpyo, hpxo],
      fun b => by cases b; exacts [hpyd, hpxd],
      fun b => by cases b; exacts [hiy, hix],
      fun b => by cases b; exacts [hiyo, hixo],
      fun b => by cases b; exacts [hiyd, hixd]⟩
  exact InHull.split S hS (fun b => by cases b; exacts [hy, hx])

/-- **Usual degree-`0` cone closure in `InHull`**: if `x, y ∈ InHull u ι`, `x'` is retracted onto
`x` via closed odd arrows of degrees `1` and `-1` (modeling `x' ≅ x[1]`), and `c` is the twisted
cone `C.Cone u x' y c`, then `c ∈ InHull u ι`. -/
theorem inHull_shiftedCone {C : DGLinCat k} {u : C.toLinCat.Units} {I : Type} {ι : I → C.Obj}
    {x' x y c : C.Obj} (α : C.Hom x' x) (β : C.Hom x x') (hβα : C.comp x' x x' β α = u.one x')
    (hα : C.dH x' x α = 0) (hβ : C.dH x x' β = 0) (hαo : C.odd x' x α = α)
    (hβo : C.odd x x' β = β) (hαd : α ∈ C.degH x' x 1) (hβd : β ∈ C.degH x x' (-1))
    (H : C.Cone u x' y c) (hx : InHull u ι x) (hy : InHull u ι y) :
    InHull u ι c :=
  InHull.cone H (InHull.oddRetract (odd_one) α β hβα hα hβ hαo hβo hαd hβd hx) hy

/-- Identity `DGLinCat.HullFunctor`. -/
def hullFunctorId (C : DGLinCat k) (u : C.toLinCat.Units) : HullFunctor C C u u where
  obj a := a
  map _ _ := LinearMap.id
  map_comp _ _ _ _ _ := rfl
  map_one _ := rfl
  map_dH _ _ _ := rfl
  map_odd _ _ _ := rfl
  map_deg _ _ _ _ hf := hf

/-- Composition of `DGLinCat.HullFunctor`s in diagrammatic order (`F` then `G`). -/
def hullFunctorComp {C₁ C₂ C₃ : DGLinCat k} {u₁ : C₁.toLinCat.Units} {u₂ : C₂.toLinCat.Units}
    {u₃ : C₃.toLinCat.Units} (F : HullFunctor C₁ C₂ u₁ u₂) (G : HullFunctor C₂ C₃ u₂ u₃) :
    HullFunctor C₁ C₃ u₁ u₃ where
  obj a := G.obj (F.obj a)
  map a b := G.map (F.obj a) (F.obj b) ∘ₗ F.map a b
  map_comp a b c g f := by
    simp only [LinearMap.comp_apply, F.map_comp, G.map_comp]
  map_one a := by
    simp only [LinearMap.comp_apply, F.map_one, G.map_one]
  map_dH a b f := by
    simp only [LinearMap.comp_apply, F.map_dH, G.map_dH]
  map_odd a b f := by
    simp only [LinearMap.comp_apply, F.map_odd, G.map_odd]
  map_deg a b p f hf := G.map_deg _ _ p _ (F.map_deg a b p f hf)

/-- `(DGFunctor.id C).toHullFunctor` is `hullFunctorId`. -/
theorem toHullFunctor_id (C : DGCat k) :
    (DGFunctor.id C).toHullFunctor = hullFunctorId C.toDGLin C.units := rfl

/-- `(F.comp G).toHullFunctor` is `hullFunctorComp F.toHullFunctor G.toHullFunctor`. -/
theorem toHullFunctor_comp {C₁ C₂ C₃ : DGCat k} (F : DGFunctor C₁ C₂) (G : DGFunctor C₂ C₃) :
    (F.comp G).toHullFunctor = hullFunctorComp F.toHullFunctor G.toHullFunctor := rfl

/-- **Trilinear perfect-hull closure**: if `C₁`, `C₂`, `C₃` lie in the perfect hulls of `ι₁`,
`ι₂`, `ι₃`, then every object of `(C₁.tensor C₂).tensor C₃` lies in the perfect hull of the
generator triples `((ι₁ i, ι₂ j), ι₃ l)`. -/
theorem tensor3_inHull {C₁ C₂ C₃ : DGCat k} {I₁ I₂ I₃ : Type}
    {ι₁ : I₁ → C₁.Obj} {ι₂ : I₂ → C₂.Obj} {ι₃ : I₃ → C₃.Obj}
    (h₁ : ∀ a, InHull C₁.units ι₁ a) (h₂ : ∀ b, InHull C₂.units ι₂ b)
    (h₃ : ∀ c, InHull C₃.units ι₃ c) (p : ((C₁.tensor C₂).tensor C₃).Obj) :
    InHull ((C₁.tensor C₂).tensor C₃).units
      (fun ijl : (I₁ × I₂) × I₃ => ((ι₁ ijl.1.1, ι₂ ijl.1.2), ι₃ ijl.2)) p :=
  DGCat.tensor_inHull (C := C₁.tensor C₂) (D := C₃) (DGCat.tensor_inHull h₁ h₂) h₃ p

/-- **Trilinear dg-functor generator reduction**: derived natural transformations between trilinear
dg functors `U V : (C₁ ⊗ C₂) ⊗ C₃ → C'` are computed on generator triples in every degree. -/
theorem natDGCoeff_tensor3_restrictMap_cohomology_bijective {C₁ C₂ C₃ C' : DGCat k}
    {I₁ I₂ I₃ : Type} (U V : DGFunctor ((C₁.tensor C₂).tensor C₃) C')
    {ι₁ : I₁ → C₁.Obj} {ι₂ : I₂ → C₂.Obj} {ι₃ : I₃ → C₃.Obj}
    (h₁ : ∀ a, InHull C₁.units ι₁ a) (h₂ : ∀ b, InHull C₂.units ι₂ b)
    (h₃ : ∀ c, InHull C₃.units ι₃ c) (n : ℤ) :
    Function.Bijective (((natDGCoeff U V).restrictMap
      (fun ijl : (I₁ × I₂) × I₃ =>
        (((ι₁ ijl.1.1, ι₂ ijl.1.2), ι₃ ijl.2) : ((C₁.tensor C₂).tensor C₃).Obj))).cohomology n) :=
  natDGCoeff_restrictMap_cohomology_bijective U V (tensor3_inHull h₁ h₂ h₃) n

/-! ### Unification of finite-hull (`DGHullCone`/`DGHullShift`) and infinite-hull (`DGHullInf`) -/

/-- Reflexivity of `DGCoeff.ResBij`. -/
theorem resBij_refl {C : DGLinCat k} {I : Type} (M : DGCoeff C) {u : C.toLinCat.Units}
    (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) (κ : I → C.Obj) :
    M.ResBij κ id :=
  DGCoeff.resBij_of_surjective hu hone κ Function.surjective_id

/-- Extract a linear equivalence on cohomology from `DGCoeff.ResBij`. -/
def resBijEquiv {C : DGLinCat k} {I K : Type} {M : DGCoeff C} {κ : K → C.Obj} {e : I → K}
    (h : M.ResBij κ e) (n : ℤ) :
    (M.restrict κ).tower.Cohomology n ≃ₗ[k] ((M.restrict κ).restrict e).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (h n)

/-- **Infinite perfect-hull Morita equivalence** (`DGHullInf`) as a linear equivalence in every
degree `n : ℤ`. -/
def inHullRestrictEquiv {C : DGLinCat k} {I : Type} (M : DGCoeff C) {u : C.toLinCat.Units}
    (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj}
    (h : ∀ a, InHull u ι a) (n : ℤ) :
    M.tower.Cohomology n ≃ₗ[k] (M.restrict ι).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (DGCoeff.restrictMap_cohomology_bijective_inHull hu hone h n)

@[simp] theorem inHullRestrictEquiv_apply {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (h : ∀ a, InHull u ι a) (n : ℤ) (c : M.tower.Cohomology n) :
    inHullRestrictEquiv M hu hone h n c = (M.restrictMap ι).cohomology n c := rfl

/-- **Coherence of finite-hull (`DGHullCone`, `DGHullShift`) and infinite-hull (`DGHullInf`)
Morita equivalences**: when `C.Obj` is finite, the equivalences built via `DGHullCone.coneStep`,
`DGHullShift.oddRetractStep`, and `DGHullInf`'s Zorn gluing are identically equal. -/
theorem finiteHull_equiv_eq_inHull_equiv {C : DGLinCat k} {I : Type} [Finite C.Obj]
    (M : DGCoeff C) {u : C.toLinCat.Units} (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} (h : ∀ a, InHull u ι a) (n : ℤ) :
    LinearEquiv.ofBijective _
        (DGCoeff.restrictMap_cohomology_bijective_perfectHull_of_finite (M := M) hu hone h n) =
      inHullRestrictEquiv M hu hone h n := by
  ext c
  rfl

/-- Explicit reconciliation of the step-parametrized cone (`DGHullCone`) and shift (`DGHullShift`)
finite-hull bijectivity certificates on any finite hull decomposition `(ξ, S)`. -/
theorem hullCone_and_hullShift_agree {C : DGLinCat k} {I J : Type} [Finite J] (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (ξ : J → C.Obj) (hξ : ∀ j, InHull u ι (ξ j))
    (S : ∀ a, Split u (Sum.elim ι ξ) a) (hS : SplitClosed S) (n : ℤ) :
    LinearEquiv.ofBijective _
        (DGCoeff.restrictMap_cohomology_bijective_hull_cone (M := M) hu hone
          (DGCoeff.oddRetractStep hu hone) ξ hξ S hS n) =
      LinearEquiv.ofBijective _
        (DGCoeff.restrictMap_cohomology_bijective_hull_shift (M := M) hu hone
          (DGCoeff.coneStep hu hone) ξ hξ S hS n) := by
  ext c
  rfl

/-- **Two-out-of-three for arbitrary perfect hulls**: if a full subcategory `ι` contains a
subfamily `ι ∘ κ` whose perfect hull is all of `C`, then restriction to `ι` is bijective on
cohomology in every degree. -/
theorem restrictMap_cohomology_bijective_inHull_of_le {C : DGLinCat k} {I K : Type}
    (M : DGCoeff C) {u : C.toLinCat.Units} (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) {ι : I → C.Obj} (κ : K → I)
    (h : ∀ a, InHull u (ι ∘ κ) a) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) :=
  DGCoeff.restrictMap_cohomology_bijective_inHull hu hone
    (fun a => inHull_mono (fun k => ⟨κ k, rfl⟩) (h a)) n

/-- **Ambient hull descent between full subcategories**: if `ι ∘ κ` generates the ambient category
`C` via `InHull`, then restriction from `C.full ι` to `C.full (ι ∘ κ)` is bijective on cohomology
in every degree (`M.ResBij ι κ`), even when intermediate cones live outside `C.full ι`. -/
theorem resBij_of_ambient_inHull {C : DGLinCat k} {I K : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (κ : K → I) (h : ∀ a, InHull u (ι ∘ κ) a) :
    M.ResBij ι κ := fun n => by
  have hC := DGCoeff.restrictMap_cohomology_bijective_inHull (M := M) hu hone h n
  have hI := restrictMap_cohomology_bijective_inHull_of_le M hu hone κ h n
  rw [← M.restrictMap_comp_cohomology ι κ n] at hC
  exact (Function.Bijective.of_comp_iff _ hI).mp hC

/-- **Generator independence for arbitrary perfect hulls**: two generating families `ι` and `κ`
with `∀ a, InHull u ι a` and `∀ a, InHull u κ a` yield canonically isomorphic transformation-tower
cohomology in every degree. -/
def hullGeneratorsCohomologyEquiv {C : DGLinCat k} {I J : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} {κ : J → C.Obj} (hι : ∀ a, InHull u ι a) (hκ : ∀ a, InHull u κ a) (n : ℤ) :
    (M.restrict ι).tower.Cohomology n ≃ₗ[k] (M.restrict κ).tower.Cohomology n :=
  (inHullRestrictEquiv M hu hone hι n).symm.trans (inHullRestrictEquiv M hu hone hκ n)

theorem hullGeneratorsCohomologyEquiv_refl {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (hι : ∀ a, InHull u ι a) (n : ℤ) :
    hullGeneratorsCohomologyEquiv M hu hone hι hι n = LinearEquiv.refl k _ := by
  ext c
  simp [hullGeneratorsCohomologyEquiv]

theorem hullGeneratorsCohomologyEquiv_symm {C : DGLinCat k} {I J : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} {κ : J → C.Obj} (hι : ∀ a, InHull u ι a) (hκ : ∀ a, InHull u κ a) (n : ℤ) :
    (hullGeneratorsCohomologyEquiv M hu hone hι hκ n).symm =
      hullGeneratorsCohomologyEquiv M hu hone hκ hι n := rfl

theorem hullGeneratorsCohomologyEquiv_trans {C : DGLinCat k} {I J L : Type} (M : DGCoeff C)
    {u : C.toLinCat.Units} (hu : M.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} {κ : J → C.Obj} {μ : L → C.Obj}
    (hι : ∀ a, InHull u ι a) (hκ : ∀ a, InHull u κ a) (hμ : ∀ a, InHull u μ a) (n : ℤ) :
    (hullGeneratorsCohomologyEquiv M hu hone hι hκ n).trans
        (hullGeneratorsCohomologyEquiv M hu hone hκ hμ n) =
      hullGeneratorsCohomologyEquiv M hu hone hι hμ n := by
  ext c
  simp only [hullGeneratorsCohomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-! ### Morita descent of quasi-isomorphisms from generators to the perfect hull -/

/-- **Morita descent for `DGCoeff.Hom`**: over a perfect hull `∀ a, InHull u ι a`, a morphism of
unital dg bimodule coefficients induces a bijection on tower cohomology in degree `n` if and only
if its restriction to the generators `ι` does. -/
theorem dgCoeffHom_cohomology_bijective_iff_restrict_inHull {C : DGLinCat k} {I : Type}
    {M N : DGCoeff C} (F : DGCoeff.Hom M N) {u : C.toLinCat.Units}
    (hM : M.Unital u) (hN : N.Unital u) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {ι : I → C.Obj} (h : ∀ a, InHull u ι a) (n : ℤ) :
    Function.Bijective (F.toTowerMap.cohomology n) ↔
      Function.Bijective ((F.restrict ι).toTowerMap.cohomology n) := by
  have hbM := DGCoeff.restrictMap_cohomology_bijective_inHull (M := M) hM hone h n
  have hbN := DGCoeff.restrictMap_cohomology_bijective_inHull (M := N) hN hone h n
  have hsq :
      ⇑((F.restrict ι).toTowerMap.cohomology n) ∘ ⇑((M.restrictMap ι).cohomology n) =
        ⇑((N.restrictMap ι).cohomology n) ∘ ⇑(F.toTowerMap.cohomology n) :=
    funext fun c => LinearMap.congr_fun (F.restrictMap_comp_toTowerMap_cohomology ι n) c
  constructor
  · intro hF
    have hcomp :
        Function.Bijective
          (⇑((F.restrict ι).toTowerMap.cohomology n) ∘ ⇑((M.restrictMap ι).cohomology n)) := by
      rw [hsq]
      exact hbN.comp hF
    exact (Function.Bijective.of_comp_iff _ hbM).mp hcomp
  · intro hFr
    have hcomp :
        Function.Bijective
          (⇑((N.restrictMap ι).cohomology n) ∘ ⇑(F.toTowerMap.cohomology n)) := by
      rw [← hsq]
      exact hFr.comp hbM
    exact (Function.Bijective.of_comp_iff' hbN _).mp hcomp

/-- **Generator-checked bimodule quasi-isomorphism descent over a field** (`DGTowerMap` +
`DGHullInf` + `DGHullExact`): over a field `K`, a strict dg bimodule map `Φ : Bimodule.Hom P Q`
over a dg category `C` whose objects lie in `InHull C.units ι` induces a bijection on
transformation-tower cohomology in every degree as soon as `Φ.app (ι i) (ι j)` is a
quasi-isomorphism for all generators `i, j`. -/
theorem bimoduleHom_cohomology_bijective_of_generators_quasiIso_field {K : Type} [Field K]
    {C : DGCat K} {I : Type} {P Q : Bimodule C C} (Φ : Bimodule.Hom P Q) {ι : I → C.Obj}
    (h : ∀ a, InHull C.units ι a) (hΦ : ∀ i j, (Φ.app (ι i) (ι j)).QuasiIso) (n : ℤ) :
    Function.Bijective (Φ.toTowerMap.cohomology n) := by
  refine (dgCoeffHom_cohomology_bijective_iff_restrict_inHull Φ.toDGCoeffHom
    P.toDGCoeff_unital Q.toDGCoeff_unital C.units_one_mem h n).mpr ?_
  exact (bimoduleHomRestrictFull Φ ι).toTowerMap_cohomology_bijective_of_quasiIso hΦ n

/-- **Generator-checked bimodule quasi-isomorphism descent over linear projective generators**
(any commutative ring `k`): if `(C.full ι).IsLinear` with projective generator Homs and
`Φ.app (ι i) (ι j)` is a quasi-isomorphism on all generator pairs, then `Φ.toTowerMap` induces a
bijection on `Tower.Cohomology n` over the entire perfect hull `C` in every degree `n`. -/
theorem bimoduleHom_cohomology_bijective_of_generators_quasiIso_linear {C : DGCat k} {I : Type}
    {P Q : Bimodule C C} (Φ : Bimodule.Hom P Q) {ι : I → C.Obj}
    (h : ∀ a, InHull C.units ι a) (hι : (C.full ι).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (ι i) (ι j)).V]
    (hΦ : ∀ i j, (Φ.app (ι i) (ι j)).QuasiIso) (n : ℤ) :
    Function.Bijective (Φ.toTowerMap.cohomology n) := by
  refine (dgCoeffHom_cohomology_bijective_iff_restrict_inHull Φ.toDGCoeffHom
    P.toDGCoeff_unital Q.toDGCoeff_unital C.units_one_mem h n).mpr ?_
  exact (bimoduleHomRestrictFull Φ ι).toTowerMap_cohomology_bijective_of_quasiIso_linear hι hΦ n

/-! ### Bundled package: `DGHullMoritaPackage` -/

/-- Bundled perfect-hull Morita-invariance package for a dg category `C` generated by a family
`gen : I → C.Obj`, unifying `DGHull`, `DGHullCone`, `DGHullShift`, `DGHullInf`, and
`DGHullExact`. -/
structure DGHullMoritaPackage (C : DGCat k) (I : Type) where
  /-- The generating family of objects of `C`. -/
  gen : I → C.Obj
  /-- Every object of `C` lies in the perfect hull of `gen`. -/
  inHull : ∀ a : C.Obj, InHull C.units gen a

namespace DGHullMoritaPackage

variable {C C' : DGCat k} {I J : Type}

/-- Transformation-tower cohomology equivalence for any strict dg bimodule `P : Bimodule C C`. -/
def bimoduleEquiv (H : DGHullMoritaPackage C I) (P : Bimodule C C) (n : ℤ) :
    P.toDGCoeff.tower.Cohomology n ≃ₗ[k] (P.toDGCoeff.restrict H.gen).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (P.toDGCoeff_restrictMap_cohomology_bijective H.inHull n)

/-- Transformation-tower cohomology equivalence for any pair of dg functors `U V : C → C'`. -/
def natEquiv (H : DGHullMoritaPackage C I) (U V : DGFunctor C C') (n : ℤ) :
    (natDGCoeff U V).tower.Cohomology n ≃ₗ[k]
      (natDGCoeff (U.restrict H.gen) (V.restrict H.gen)).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (natDGCoeff_restrictMap_cohomology_bijective U V H.inHull n)

@[simp] theorem natEquiv_apply (H : DGHullMoritaPackage C I) (U V : DGFunctor C C') (n : ℤ)
    (c : (natDGCoeff U V).tower.Cohomology n) :
    H.natEquiv U V n c = ((natDGCoeff U V).restrictMap H.gen).cohomology n c := rfl

/-- Degree-`0` derived-transformation Morita equivalence `U → V`. -/
def natH0Equiv (H : DGHullMoritaPackage C I) (U V : DGFunctor C C') :
    (natDGCoeff U V).tower.H0 ≃ₗ[k]
      (natDGCoeff (U.restrict H.gen) (V.restrict H.gen)).tower.H0 :=
  H.natEquiv U V 0

/-- Strict natural transformation vanishing on a perfect hull is detected on generators. -/
theorem strictNatTrans_eq_zero_iff_restrict (H : DGHullMoritaPackage C I) {U V : DGFunctor C C'}
    (η : StrictNatTrans U V) :
    StrictNatTrans.toTowerH0 η = 0 ↔ StrictNatTrans.toTowerH0 (η.restrict H.gen) = 0 := by
  constructor
  · intro h
    rw [← StrictNatTrans.restrictMap_toTowerH0 η H.gen, h, map_zero]
  · intro h
    apply (H.natH0Equiv U V).injective
    rw [natH0Equiv, natEquiv_apply, StrictNatTrans.restrictMap_toTowerH0, h]
    exact (LinearMap.map_zero (H.natH0Equiv U V).toLinearMap).symm

/-- Equality of strict natural transformations in `Tower.H0` over a perfect hull is detected on
generators. -/
theorem strictNatTrans_eq_iff_restrict (H : DGHullMoritaPackage C I) {U V : DGFunctor C C'}
    (η θ : StrictNatTrans U V) :
    StrictNatTrans.toTowerH0 η = StrictNatTrans.toTowerH0 θ ↔
      StrictNatTrans.toTowerH0 (η.restrict H.gen) =
        StrictNatTrans.toTowerH0 (θ.restrict H.gen) := by
  constructor
  · intro h
    rw [← StrictNatTrans.restrictMap_toTowerH0 η H.gen,
      ← StrictNatTrans.restrictMap_toTowerH0 θ H.gen, h]
  · intro h
    apply (H.natH0Equiv U V).injective
    simpa only [natH0Equiv, natEquiv_apply, StrictNatTrans.restrictMap_toTowerH0] using h

/-- Monoidal tensor product of two perfect-hull Morita packages (`DGHullExact`). -/
def tensor {C₁ C₂ : DGCat k} (H₁ : DGHullMoritaPackage C₁ I) (H₂ : DGHullMoritaPackage C₂ J) :
    DGHullMoritaPackage (C₁.tensor C₂) (I × J) where
  gen ij := (H₁.gen ij.1, H₂.gen ij.2)
  inHull := DGCat.tensor_inHull H₁.inHull H₂.inHull

/-- Upgrade a generator-wise quasi-isomorphism over a field to a full-hull
`DGBimoduleQuasiIsoPackage`. -/
def bimoduleQuasiIsoOfGeneratorsField {K : Type} [Field K] {C : DGCat K}
    (H : DGHullMoritaPackage C I) {P Q : Bimodule C C} (Φ : Bimodule.Hom P Q)
    (hΦ : ∀ i j, (Φ.app (H.gen i) (H.gen j)).QuasiIso) :
    DGBimoduleQuasiIsoPackage P Q where
  hom := Φ
  cohomologyBijective n :=
    bimoduleHom_cohomology_bijective_of_generators_quasiIso_field Φ H.inHull hΦ n

/-- Upgrade a generator-wise quasi-isomorphism over linear projective generators to a full-hull
`DGBimoduleQuasiIsoPackage` over any commutative ring `k`. -/
def bimoduleQuasiIsoOfGeneratorsLinear (H : DGHullMoritaPackage C I) {P Q : Bimodule C C}
    (Φ : Bimodule.Hom P Q) (hι : (C.full H.gen).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (H.gen i) (H.gen j)).V]
    (hΦ : ∀ i j, (Φ.app (H.gen i) (H.gen j)).QuasiIso) :
    DGBimoduleQuasiIsoPackage P Q where
  hom := Φ
  cohomologyBijective n :=
    bimoduleHom_cohomology_bijective_of_generators_quasiIso_linear Φ H.inHull hι hΦ n

end DGHullMoritaPackage

end HullExactInfPackage

/-! ## 4. Split Generators, Cohomological Generation & Morita Invariance Package -/

section SplitGeneratorsPackage

open Finset Fam DGCat DGLinCat

variable {k : Type} [CommRing k]

/-! ### Exact inverse identification and splitting-independence of `Coeff.extendMap` -/

/-- **Left inverse on cohomology**: `(M.extendMap S).cohomology n ∘ (M.restrictMap ι).cohomology n`
is the identity on `M.tower.Cohomology n`, via the homotopy `Coeff.htpy S hu`. -/
theorem extendMap_comp_restrictMap_cohomology {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a) (hu : M.Unital u) (n : ℤ) :
    (M.extendMap S).cohomology n ∘ₗ (M.restrictMap ι).cohomology n = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨hdeg, hker⟩ := Submodule.mem_inf.mp φ.prop
  obtain ⟨ψ, hψ, hDψ⟩ := (Coeff.htpy S hu).exists_primitive hdeg (LinearMap.mem_ker.mp hker)
  change M.tower.classOf ((M.extendMap S).cyclesMap n ((M.restrictMap ι).cyclesMap n φ)) =
    M.tower.classOf φ
  refine (M.tower.classOf_eq_iff _ _).mpr ⟨-ψ, neg_mem hψ, ?_⟩
  rw [map_neg, hDψ]
  funext s
  change -((φ : M.tower.Tot) s - (M.extendMap S).f s ((M.restrictMap ι).f s (φ.val s))) =
    (M.extendMap S).f s ((M.restrictMap ι).f s (φ.val s)) - (φ : M.tower.Tot) s
  rw [neg_sub]

/-- **`Coeff.extendMap` is the exact inverse of `Coeff.restrictCohomologyEquiv`**: on cohomology
in every degree `n : ℤ`, `(M.extendMap S).cohomology n` equals
`(M.restrictCohomologyEquiv hu S n).symm`. -/
theorem extendMap_cohomology_eq_symm {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a) (hu : M.Unital u) (n : ℤ) :
    (M.extendMap S).cohomology n = (M.restrictCohomologyEquiv hu S n).symm.toLinearMap := by
  refine LinearMap.ext fun y => ?_
  have hy := (M.restrictCohomologyEquiv hu S n).apply_symm_apply y
  conv_lhs => rw [← hy]
  exact LinearMap.congr_fun (extendMap_comp_restrictMap_cohomology M S hu n) _

/-- **Right inverse on cohomology**: `(M.restrictMap ι).cohomology n ∘ (M.extendMap S).cohomology n`
is the identity on `(M.restrict ι).tower.Cohomology n`. -/
theorem restrictMap_comp_extendMap_cohomology {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a) (hu : M.Unital u) (n : ℤ) :
    (M.restrictMap ι).cohomology n ∘ₗ (M.extendMap S).cohomology n = LinearMap.id := by
  rw [extendMap_cohomology_eq_symm M S hu n]
  exact LinearMap.ext fun y => (M.restrictCohomologyEquiv hu S n).apply_symm_apply y

/-- **Splitting independence**: the map `(M.extendMap S).cohomology n` induced on cohomology by
extension from split generators `ι` is independent of the choice of splittings `S`. -/
theorem extendMap_cohomology_indep_of_split {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} (S₁ S₂ : ∀ a, Split u ι a) (hu : M.Unital u) (n : ℤ) :
    (M.extendMap S₁).cohomology n = (M.extendMap S₂).cohomology n := by
  rw [extendMap_cohomology_eq_symm M S₁ hu n, extendMap_cohomology_eq_symm M S₂ hu n]
  refine LinearMap.ext fun y => (M.restrictCohomologyEquiv hu S₁ n).injective ?_
  change (M.restrictMap ι).cohomology n ((M.restrictCohomologyEquiv hu S₁ n).symm y) =
    (M.restrictMap ι).cohomology n ((M.restrictCohomologyEquiv hu S₂ n).symm y)
  have h1 := (M.restrictCohomologyEquiv hu S₁ n).apply_symm_apply y
  have h2 := (M.restrictCohomologyEquiv hu S₂ n).apply_symm_apply y
  exact h1.trans h2.symm

/-- Groupoid reflexivity of `Coeff.generatorsCohomologyEquiv`. -/
theorem generatorsCohomologyEquiv_refl {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} (hu : M.Unital u) (S : ∀ a, Split u ι a) (n : ℤ) :
    M.generatorsCohomologyEquiv hu S S n = LinearEquiv.refl k _ := by
  ext c
  simp [Coeff.generatorsCohomologyEquiv]

/-- Groupoid symmetry of `Coeff.generatorsCohomologyEquiv`. -/
theorem generatorsCohomologyEquiv_symm {C : LinCat k} {I K : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} {κ : K → C.Obj} (hu : M.Unital u)
    (S : ∀ a, Split u ι a) (T : ∀ a, Split u κ a) (n : ℤ) :
    (M.generatorsCohomologyEquiv hu S T n).symm = M.generatorsCohomologyEquiv hu T S n := rfl

/-- Groupoid transitivity of `Coeff.generatorsCohomologyEquiv`. -/
theorem generatorsCohomologyEquiv_trans {C : LinCat k} {I K L : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} {κ : K → C.Obj} {μ : L → C.Obj} (hu : M.Unital u)
    (S : ∀ a, Split u ι a) (T : ∀ a, Split u κ a) (U : ∀ a, Split u μ a) (n : ℤ) :
    (M.generatorsCohomologyEquiv hu S T n).trans (M.generatorsCohomologyEquiv hu T U n) =
      M.generatorsCohomologyEquiv hu S U n := by
  ext c
  simp only [Coeff.generatorsCohomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-! ### Degree-`0` bridge between linear split generation and dg perfect hulls -/

/-- `DGLinCat.Degree0` restricts to any full dg linear subcategory. -/
theorem degree0_restrict {C : DGLinCat k} {I : Type} (h0 : C.Degree0) (ι : I → C.Obj) :
    (C.full ι).Degree0 where
  dH_eq i j f := h0.dH_eq (ι i) (ι j) f
  odd_eq i j f := h0.odd_eq (ι i) (ι j) f
  deg_zero i j f := h0.deg_zero (ι i) (ι j) f
  eq_zero i j p f hp hf := h0.eq_zero (ι i) (ι j) p f hp hf

/-- Over a degree-`0` dg linear category, every linear splitting is `SplitClosedAt`. -/
theorem splitClosedAt_of_degree0 {C : DGLinCat k} {u : C.toLinCat.Units} {I : Type}
    {ι : I → C.Obj} {a : C.Obj} (h0 : C.Degree0) (S : Split u ι a) :
    SplitClosedAt S where
  i_dH j := h0.dH_eq _ _ (S.i j)
  i_odd j := h0.odd_eq _ _ (S.i j)
  i_deg j := h0.deg_zero _ _ (S.i j)
  p_dH j := h0.dH_eq _ _ (S.p j)
  p_odd j := h0.odd_eq _ _ (S.p j)
  p_deg j := h0.deg_zero _ _ (S.p j)

/-- Over a degree-`0` dg linear category, any object split over `ι` lies in `InHull u ι`. -/
theorem inHull_of_split_degree0 {C : DGLinCat k} {u : C.toLinCat.Units} {I : Type}
    {ι : I → C.Obj} {a : C.Obj} (h0 : C.Degree0) (S : Split u ι a) :
    InHull u ι a :=
  InHull.split S (splitClosedAt_of_degree0 h0 S) (fun i => InHull.gen i)

/-- The degree-`0` comparison equivalence `DGCoeff.cohomologyEquiv` commutes strictly with
restriction `restrictMap ι`. -/
theorem cohomologyEquiv_restrict_comm {C : DGLinCat k} {I : Type} (M : DGCoeff C)
    (h0 : C.Degree0) (ι : I → C.Obj) (n : ℤ) (c : M.tower.Cohomology n) :
    (M.restrict ι).cohomologyEquiv (degree0_restrict h0 ι) n ((M.restrictMap ι).cohomology n c) =
      ((M.toCoeff h0).restrictMap ι).cohomology n (M.cohomologyEquiv h0 n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- Specialization of `cohomologyEquiv_restrict_comm` to `natDGCoeff U V` and `natCoeff hC U V`. -/
theorem natCohomologyEquiv_restrict_comm {C C' : DGCat k} {I : Type} (hC : C.IsLinear)
    (U V : DGFunctor C C') (ι : I → C.Obj) (n : ℤ) (c : (natDGCoeff U V).tower.Cohomology n) :
    let hι : (C.full ι).IsLinear :=
      ⟨fun i j f => hC.d_eq_zero (ι i) (ι j) f, fun i j f => hC.mem_hPart (ι i) (ι j) f⟩
    natCohomologyEquiv hι (U.restrict ι) (V.restrict ι) n
        (((natDGCoeff U V).restrictMap ι).cohomology n c) =
      ((natCoeff hC U V).restrictMap ι).cohomology n (natCohomologyEquiv hC U V n c) :=
  cohomologyEquiv_restrict_comm (natDGCoeff U V) hC.degree0 ι n c

/-! ### Rigidity-level unique `H^0` lifting and detection on split generators -/

/-- Under split generation, vanishing of tower cohomology in degree `n` is equivalent to vanishing
on the generator subcategory. -/
theorem coeff_cohomology_eq_zero_iff_restrict {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} (hu : M.Unital u) (S : ∀ a, Split u ι a) (n : ℤ) :
    (∀ c : M.tower.Cohomology n, c = 0) ↔
      (∀ c : (M.restrict ι).tower.Cohomology n, c = 0) := by
  let e := M.restrictCohomologyEquiv hu S n
  constructor
  · intro h c
    rw [← e.apply_symm_apply c, h (e.symm c), map_zero]
  · intro h c
    exact e.injective ((h (e c)).trans (map_zero e).symm)

/-- **Rigidity-level generator detection in `Tower.H0`** (`Generators` + `TowerCohomology`):
under `M.NegExact` and projective Hom modules, a degree-`0` cocycle `φ` represents `0` in
`M.tower.H0` if and only if each generator component `φ 0 (ι i)` is a coboundary of a degree-`-1`
element. -/
theorem classOf_eq_zero_iff_generators_coboundary {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]
    (hu : M.Unital u) (hS : ∀ a, Nonempty (Split u ι a)) (hneg : M.NegExact)
    (φ : M.tower.cycles 0) :
    M.tower.classOf φ = 0 ↔
      ∀ i, ∃ y ∈ M.deg (ι i) (ι i) (-1), M.d (ι i) (ι i) y = φ.val 0 (ι i) := by
  rw [M.tower.classOf_eq_zero_iff]
  constructor
  · rintro ⟨ψ, hψ, hDψ⟩ i
    refine ⟨ψ 0 (ι i), ?_, ?_⟩
    · have h0 := hψ 0 (ι i)
      change ψ 0 (ι i) ∈ M.deg (ι i) (ι i) (0 - 1 - ((0 : ℕ) : ℤ)) at h0
      rwa [show (0 : ℤ) - 1 - ((0 : ℕ) : ℤ) = -1 by norm_num] at h0
    · exact (congrFun (Tower.D_zero M.tower ψ) (ι i)).symm.trans (congrFun (congrFun hDψ 0) (ι i))
  · intro h0
    exact M.exists_primitive_of_generators hu hS hneg φ.prop.1 (LinearMap.mem_ker.mp φ.prop.2) h0

/-- **Rigidity-level unique `H^0` lifting from generators**: under `M.NegExact` and projective
Homs, every degree-`0` generator-natural family `x : ∀ i, (M.B (ι i)).X (ι i)` lifts to a UNIQUE
cohomology class `c : M.tower.H0` represented by a cocycle matching `x` up to coboundaries at the
generators. -/
theorem existsUnique_H0_of_generators {C : LinCat k} {I : Type} (M : Coeff C)
    {u : C.Units} {ι : I → C.Obj} [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]
    (hu : M.Unital u) (hS : ∀ a, Nonempty (Split u ι a)) (hneg : M.NegExact)
    (x : ∀ i, (M.B (ι i)).X (ι i)) (hx : ∀ i, x i ∈ M.deg (ι i) (ι i) 0)
    (hdx : ∀ i, M.d (ι i) (ι i) (x i) = 0)
    (hnat : ∀ i i' (f : C.Hom (ι i) (ι i')),
      ∃ y ∈ M.deg (ι i) (ι i') (-1),
        M.d (ι i) (ι i') y = M.r (ι i') f (x i') - M.l (ι i) f (x i)) :
    ∃! c : M.tower.H0, ∃ φ : M.tower.cycles 0, M.tower.classOf φ = c ∧
      ∀ i, ∃ y ∈ M.deg (ι i) (ι i) (-1), x i + M.d (ι i) (ι i) y = φ.val 0 (ι i) := by
  obtain ⟨φ₀, hφ₀, hD₀, hmatch₀⟩ := M.exists_cocycle_of_generators hu hS hneg x hx hdx hnat
  let cyc₀ : M.tower.cycles 0 :=
    ⟨φ₀, Submodule.mem_inf.mpr ⟨hφ₀, LinearMap.mem_ker.mpr hD₀⟩⟩
  refine ⟨M.tower.classOf cyc₀, ⟨cyc₀, rfl, hmatch₀⟩, ?_⟩
  rintro c ⟨φ, rfl, hmatch⟩
  have hdiff : M.tower.classOf (φ - cyc₀) = 0 := by
    refine (classOf_eq_zero_iff_generators_coboundary M hu hS hneg (φ - cyc₀)).mpr fun i => ?_
    obtain ⟨y₁, hy₁, hdy₁⟩ := hmatch i
    obtain ⟨y₀, hy₀, hdy₀⟩ := hmatch₀ i
    refine ⟨y₁ - y₀, sub_mem hy₁ hy₀, ?_⟩
    change M.d (ι i) (ι i) (y₁ - y₀) = φ.val 0 (ι i) - φ₀ 0 (ι i)
    rw [map_sub, ← hdy₁, ← hdy₀]
    abel
  have heq : M.tower.classOf φ - M.tower.classOf cyc₀ = M.tower.classOf (φ - cyc₀) := rfl
  exact sub_eq_zero.mp (heq.trans hdiff)

/-! ### Bundled packages: `SplitGeneratorsMoritaPackage` and `RigidSplitGeneratorsPackage` -/

/-- Bundled split-generator Morita-invariance package over a linear category `C` unifying
`Generators`, `GeneratorsMorita`, and `GeneratorsCohomology`. -/
structure SplitGeneratorsMoritaPackage (C : LinCat k) (I : Type) where
  /-- Units of the linear category `C`. -/
  units : C.Units
  /-- The split-generating family `ι : I → C.Obj`. -/
  gen : I → C.Obj
  /-- Explicit splittings of every object of `C` over `gen`. -/
  split : ∀ a, Split units gen a
  /-- The complex of `C`-`C`-bimodules. -/
  coeff : Coeff C
  /-- Unitality of `coeff`. -/
  unital : coeff.Unital units

namespace SplitGeneratorsMoritaPackage

variable {C : LinCat k} {I K : Type}

/-- Restriction linear equivalence on cohomology in every degree `n : ℤ`. -/
def restrictEquiv (P : SplitGeneratorsMoritaPackage C I) (n : ℤ) :
    P.coeff.tower.Cohomology n ≃ₗ[k] (P.coeff.restrict P.gen).tower.Cohomology n :=
  P.coeff.restrictCohomologyEquiv P.unital P.split n

/-- The exact inverse of `restrictEquiv` is `(P.coeff.extendMap P.split).cohomology n`. -/
theorem extend_eq_symm (P : SplitGeneratorsMoritaPackage C I) (n : ℤ) :
    (P.coeff.extendMap P.split).cohomology n = (P.restrictEquiv n).symm.toLinearMap :=
  extendMap_cohomology_eq_symm P.coeff P.split P.unital n

/-- Total-complex homotopy equation `D h + h D = 1 - E R` (`DGConeTwist` + `GeneratorsMorita`). -/
theorem htpy_tot_eq (P : SplitGeneratorsMoritaPackage C I) (φ : P.coeff.tower.Tot) :
    P.coeff.tower.D (P.coeff.tower.htot (P.coeff.htpyCol P.split) φ) +
        P.coeff.tower.htot (P.coeff.htpyCol P.split) (P.coeff.tower.D φ) =
      φ - (P.coeff.extendMap P.split).tot ((P.coeff.restrictMap P.gen).tot φ) :=
  (Coeff.htpy P.split P.unital).tot_eq φ

/-- Transitive refinement along a second generating family `κ : K → C.Obj` splitting `P.gen`. -/
def refineTrans (P : SplitGeneratorsMoritaPackage C I) {κ : K → C.Obj}
    (T : ∀ i, Split P.units κ (P.gen i)) :
    SplitGeneratorsMoritaPackage C K where
  units := P.units
  gen := κ
  split a := (P.split a).trans T
  coeff := P.coeff
  unital := P.unital

/-- Comparison equivalence with any second family of split generators `κ` of `C`. -/
def compareGenerators (P : SplitGeneratorsMoritaPackage C I) {κ : K → C.Obj}
    (T : ∀ a, Split P.units κ a) (n : ℤ) :
    (P.coeff.restrict P.gen).tower.Cohomology n ≃ₗ[k]
      (P.coeff.restrict κ).tower.Cohomology n :=
  P.coeff.generatorsCohomologyEquiv P.unital P.split T n

/-- Constructor for two dg functors `U V : C → C'` out of a linear dg category `C.IsLinear` with
split generators `ι`. -/
def ofLinearDGCat {C C' : DGCat k} (hC : C.IsLinear) (U V : DGFunctor C C')
    (ι : I → C.Obj) (S : ∀ a, Split C.units ι a) :
    SplitGeneratorsMoritaPackage C.toLin I where
  units := C.units
  gen := ι
  split := S
  coeff := natCoeff hC U V
  unital :=
    ⟨fun a b x => (natDGCoeff_unital U V).l_one a b x,
      fun a b x => (natDGCoeff_unital U V).r_one a b x⟩

end SplitGeneratorsMoritaPackage

/-- Rigidity-augmented split-generator package adding negative-degree acyclicity and projective
Hom modules (`Generators` + `GeneratorsCohomology` + `GeneratorsMorita`). -/
structure RigidSplitGeneratorsPackage (C : LinCat k) (I : Type) extends
    SplitGeneratorsMoritaPackage C I where
  /-- Negative-degree vertical exactness of `coeff`. -/
  negExact : coeff.NegExact
  /-- Projectivity of all Hom modules of `C`. -/
  homProjective : ∀ a b : C.Obj, Module.Projective k (C.Hom a b)

namespace RigidSplitGeneratorsPackage

variable {C : LinCat k} {I : Type}

/-- Negative-degree tower cohomology vanishes over `C`. -/
theorem cohomology_eq_zero_of_neg (P : RigidSplitGeneratorsPackage C I) {n : ℤ} (hn : n < 0)
    (c : P.coeff.tower.Cohomology n) : c = 0 := by
  have := P.homProjective
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact P.coeff.tower.classOf_eq_zero_of_neg (P.coeff.tower_negExact P.negExact) hn φ

/-- Negative-degree tower cohomology also vanishes on the restricted generator tower. -/
theorem restrict_cohomology_eq_zero_of_neg (P : RigidSplitGeneratorsPackage C I) {n : ℤ}
    (hn : n < 0) (c : (P.coeff.restrict P.gen).tower.Cohomology n) : c = 0 :=
  (coeff_cohomology_eq_zero_iff_restrict P.coeff P.unital P.split n).mp
    (P.cohomology_eq_zero_of_neg hn) c

/-- Detection of zero in `H^0` via generator-level coboundaries. -/
theorem classOf_eq_zero_iff_generators (P : RigidSplitGeneratorsPackage C I)
    (φ : P.coeff.tower.cycles 0) :
    P.coeff.tower.classOf φ = 0 ↔
      ∀ i, ∃ y ∈ P.coeff.deg (P.gen i) (P.gen i) (-1),
        P.coeff.d (P.gen i) (P.gen i) y = φ.val 0 (P.gen i) := by
  have := P.homProjective
  exact classOf_eq_zero_iff_generators_coboundary P.coeff P.unital
    (fun a => ⟨P.split a⟩) P.negExact φ

/-- Unique lifting of generator-natural degree-`0` families into `P.coeff.tower.H0`. -/
theorem existsUnique_H0 (P : RigidSplitGeneratorsPackage C I)
    (x : ∀ i, (P.coeff.B (P.gen i)).X (P.gen i))
    (hx : ∀ i, x i ∈ P.coeff.deg (P.gen i) (P.gen i) 0)
    (hdx : ∀ i, P.coeff.d (P.gen i) (P.gen i) (x i) = 0)
    (hnat : ∀ i i' (f : C.Hom (P.gen i) (P.gen i')),
      ∃ y ∈ P.coeff.deg (P.gen i) (P.gen i') (-1),
        P.coeff.d (P.gen i) (P.gen i') y =
          P.coeff.r (P.gen i') f (x i') - P.coeff.l (P.gen i) f (x i)) :
    ∃! c : P.coeff.tower.H0, ∃ φ : P.coeff.tower.cycles 0, P.coeff.tower.classOf φ = c ∧
      ∀ i, ∃ y ∈ P.coeff.deg (P.gen i) (P.gen i) (-1),
        x i + P.coeff.d (P.gen i) (P.gen i) y = φ.val 0 (P.gen i) := by
  have := P.homProjective
  exact existsUnique_H0_of_generators P.coeff P.unital (fun a => ⟨P.split a⟩) P.negExact
    x hx hdx hnat

end RigidSplitGeneratorsPackage

end SplitGeneratorsPackage

/-! ## 5. Master DG-Hull & Morita-Tower Unifying Assembly -/

section MasterAssembly

open DGCat GComplex TensorProduct DGLinCat

variable {k : Type} [CommRing k]

/-! ### Tensor products of linear dg categories -/

/-- The tensor product of two linear dg categories is linear: arrows are closed and lie in
homological degree `0`. -/
theorem isLinear_tensor {C D : DGCat k} (hC : C.IsLinear) (hD : D.IsLinear) :
    (C.tensor D).IsLinear where
  d_eq_zero a b f := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    refine TensorProduct.inductionOn f (fun x y => ?_) (fun u v hu hv => by
      rw [map_add, hu, hv, add_zero])
    change (C.Hom a₁ b₁).d x ⊗ₜ y + (C.Hom a₁ b₁).sgn x ⊗ₜ (D.Hom a₂ b₂).d y = 0
    rw [hC.d_eq_zero, hD.d_eq_zero, zero_tmul, tmul_zero, add_zero]
  mem_hPart a b f := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    refine TensorProduct.inductionOn f (fun x y => ?_) (fun u v hu hv => add_mem hu hv)
    have h := (GComplex.Hom.id ((C.Hom a₁ b₁).tensor (D.Hom a₂ b₂))).tmul_mem_hPart
      (hC.mem_hPart a₁ b₁ x) (hD.mem_hPart a₂ b₂ y)
    rwa [add_zero] at h

/-- If the full subcategories on `ι₁` and `ι₂` are linear, then the full subcategory of
`C.tensor D` on the generator pairs `(ι₁ i, ι₂ j)` is linear. -/
theorem isLinear_full_tensor {C D : DGCat k} {I J : Type} {ι₁ : I → C.Obj} {ι₂ : J → D.Obj}
    (h₁ : (C.full ι₁).IsLinear) (h₂ : (D.full ι₂).IsLinear) :
    ((C.tensor D).full (fun ij : I × J => (ι₁ ij.1, ι₂ ij.2))).IsLinear where
  d_eq_zero ij kl f := (isLinear_tensor h₁ h₂).d_eq_zero ij kl f
  mem_hPart ij kl f := (isLinear_tensor h₁ h₂).mem_hPart ij kl f

/-! ### Flagship Master Package #1: `DGHullMoritaMaster` (general commutative ring `k`) -/

/-- **Master Route S DG-Hull & Morita-Tower Assembly** (over any commutative ring `k`): unifies
all fifteen strict dg-tower, cone, shift, hull, and split-generator leaves for a pair of dg
functors `U V : C → C'` out of the perfect hull of linear generators `gen : I → C.Obj`. -/
structure DGHullMoritaMaster (C C' : DGCat k) (I : Type) where
  /-- Perfect-hull Morita package for `C` (`DGHull`, `DGHullCone`, `DGHullShift`, `DGHullInf`,
  `DGHullExact`). -/
  hullPkg : DGHullMoritaPackage C I
  /-- Source dg functor `U : C → C'`. -/
  U : DGFunctor C C'
  /-- Target dg functor `V : C → C'`. -/
  V : DGFunctor C C'
  /-- The full dg subcategory on the generators is linear (degree `0`, zero differential). -/
  generatorsLinear : (C.full hullPkg.gen).IsLinear

namespace DGHullMoritaMaster

variable {C C' : DGCat k} {I : Type}

/-- Linear-source comparison package on the generator subcategory (`DGTower` + `DGBimodule` +
`DGTowerMap`). -/
theorem linearCmp (M : DGHullMoritaMaster C C' I) :
    LinearSourceComparisonPackage (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen) :=
  LinearSourceComparisonPackage.ofIsLinear M.generatorsLinear _ _

/-- **End-to-end master Morita equivalence** in every degree `n : ℤ`: identifies the full
perfect-hull dg transformation cohomology `(natDGCoeff U V).tower.Cohomology n` with the
linear-source generator tower cohomology `(natCoeff hι (U.restrict gen) (V.restrict gen)).tower`. -/
def masterEquiv (M : DGHullMoritaMaster C C' I) (n : ℤ) :
    (natDGCoeff M.U M.V).tower.Cohomology n ≃ₗ[k]
      (natCoeff M.generatorsLinear (M.U.restrict M.hullPkg.gen)
        (M.V.restrict M.hullPkg.gen)).tower.Cohomology n :=
  (M.hullPkg.natEquiv M.U M.V n).trans (M.linearCmp.cohomologyEquiv n)

/-- **End-to-end master `H^0` derived natural transformation equivalence**. -/
def masterH0Equiv (M : DGHullMoritaMaster C C' I) :
    (natDGCoeff M.U M.V).tower.H0 ≃ₗ[k]
      (natCoeff M.generatorsLinear (M.U.restrict M.hullPkg.gen)
        (M.V.restrict M.hullPkg.gen)).tower.H0 :=
  M.masterEquiv 0

/-- **Master Theorem #1 (Strict natural transformation detection on linear generators)**:
two strict degree-`0` natural transformations `η θ : StrictNatTrans U V` represent the same
derived class in `(natDGCoeff U V).tower.H0` if and only if their restrictions to the linear
generators represent the same class in `(natCoeff hι (U|_gen) (V|_gen)).tower.H0`. -/
theorem master_strictNatTrans_detection (M : DGHullMoritaMaster C C' I)
    (η θ : StrictNatTrans M.U M.V) :
    StrictNatTrans.toTowerH0 η = StrictNatTrans.toTowerH0 θ ↔
      M.linearCmp.strictNatTransToLinearH0 (η.restrict M.hullPkg.gen) =
        M.linearCmp.strictNatTransToLinearH0 (θ.restrict M.hullPkg.gen) :=
  (M.hullPkg.strictNatTrans_eq_iff_restrict η θ).trans
    (M.linearCmp.strictNatTrans_eq_iff (η.restrict M.hullPkg.gen) (θ.restrict M.hullPkg.gen))

/-- **Master Theorem #2 (Subgenerator split-refinement coherence)**: if the linear generator
subcategory `C.full gen` is further split-generated by a subfamily `κ : J → I` (Section 4), then
the two-step reduction `C → C.full gen → C.full (gen ∘ κ)` via `masterEquiv` and
`SplitGeneratorsMoritaPackage` commutes strictly with direct infinite-hull reduction `C → gen ∘ κ`
followed by `natCohomologyEquiv`. -/
theorem master_subgenerator_refinement {J : Type} (M : DGHullMoritaMaster C C' I)
    (κ : J → I) (S : ∀ i, Split (C.full M.hullPkg.gen).units κ i) (n : ℤ)
    (c : (natDGCoeff M.U M.V).tower.Cohomology n) :
    let P := SplitGeneratorsMoritaPackage.ofLinearDGCat M.generatorsLinear
      (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen) κ S
    let hsub : ∀ a, InHull C.units (M.hullPkg.gen ∘ κ) a := fun a =>
      (M.hullPkg.inHull a).trans fun i => by
        have h1 : InHull (C.full M.hullPkg.gen).units κ i :=
          inHull_of_split_degree0 M.generatorsLinear.degree0 (S i)
        exact h1.map (fullInclFunctor C M.hullPkg.gen).toHullFunctor
    let hκ : (C.full (M.hullPkg.gen ∘ κ)).IsLinear :=
      ⟨fun j₁ j₂ f => M.generatorsLinear.d_eq_zero (κ j₁) (κ j₂) f,
        fun j₁ j₂ f => M.generatorsLinear.mem_hPart (κ j₁) (κ j₂) f⟩
    P.restrictEquiv n (M.masterEquiv n c) =
      natCohomologyEquiv hκ (M.U.restrict (M.hullPkg.gen ∘ κ))
        (M.V.restrict (M.hullPkg.gen ∘ κ)) n
        ((inHullRestrictEquiv (natDGCoeff M.U M.V) (natDGCoeff_unital M.U M.V)
          C.units_one_mem hsub n) c) := by
  intro P hsub hκ
  change ((natCoeff M.generatorsLinear (M.U.restrict M.hullPkg.gen)
      (M.V.restrict M.hullPkg.gen)).restrictMap κ).cohomology n
        (natCohomologyEquiv M.generatorsLinear (M.U.restrict M.hullPkg.gen)
          (M.V.restrict M.hullPkg.gen) n
          (((natDGCoeff M.U M.V).restrictMap M.hullPkg.gen).cohomology n c)) =
    natCohomologyEquiv hκ (M.U.restrict (M.hullPkg.gen ∘ κ))
      (M.V.restrict (M.hullPkg.gen ∘ κ)) n
      (((natDGCoeff M.U M.V).restrictMap (M.hullPkg.gen ∘ κ)).cohomology n c)
  rw [← natCohomologyEquiv_restrict_comm M.generatorsLinear
    (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen) κ n]
  have hcomp := congrFun ((natDGCoeff M.U M.V).restrictMap_comp_cohomology M.hullPkg.gen κ n) c
  exact congrArg (natCohomologyEquiv hκ (M.U.restrict (M.hullPkg.gen ∘ κ))
    (M.V.restrict (M.hullPkg.gen ∘ κ)) n) hcomp

/-- **Master Theorem #3 (Twisted-cone and odd-shift coherence)**: for any cone `c` between
generators (Section 2 `DGConeNilPackage`) and any odd retract `x` of a generator (Section 2
`DGOddRetractPackage`), restricting from `C` to `Cone.obj c gen` followed by the cone Morita
equivalence agrees strictly with `hullPkg.natEquiv`, and similarly for `Cone.obj x gen`. -/
theorem master_cone_and_shift_coherence (M : DGHullMoritaMaster C C' I)
    {i₁ i₂ : I} {cObj xObj : C.Obj}
    (H : C.toDGLin.Cone C.units (M.hullPkg.gen i₁) (M.hullPkg.gen i₂) cObj)
    (R : DGOddRetractPackage (u := C.units) (natDGCoeff M.U M.V) M.hullPkg.gen xObj)
    (n : ℤ) (z : (natDGCoeff M.U M.V).tower.Cohomology n) :
    let Pcone := DGConeNilPackage.build (M := natDGCoeff M.U M.V) H
      (natDGCoeff_unital M.U M.V) C.units_one_mem
    Pcone.cohomologyEquiv n
        (((natDGCoeff M.U M.V).restrictMap (Cone.obj cObj M.hullPkg.gen)).cohomology n z) =
      M.hullPkg.natEquiv M.U M.V n z ∧
    R.cohomologyEquiv n
        (((natDGCoeff M.U M.V).restrictMap (Cone.obj xObj M.hullPkg.gen)).cohomology n z) =
      M.hullPkg.natEquiv M.U M.V n z := by
  refine ⟨?_, ?_⟩
  · exact congrFun ((natDGCoeff M.U M.V).restrictMap_comp_cohomology
      (Cone.obj cObj M.hullPkg.gen) some n) z
  · exact congrFun ((natDGCoeff M.U M.V).restrictMap_comp_cohomology
      (Cone.obj xObj M.hullPkg.gen) some n) z

/-- **Master Theorem #4 (Rigidity-level negative vanishing and unique `H^0` classification)**:
when the linear generator coefficient `natCoeff hι (U|_gen) (V|_gen)` satisfies `NegExact` and
generator Homs are projective over `k`:
1. `(natDGCoeff U V).tower.Cohomology n` vanishes for all `n < 0`;
2. every generator-natural degree-`0` family on `gen` lifts to a UNIQUE class in
   `(natDGCoeff U V).tower.H0`;
3. a `StrictNatTrans U V` vanishes in `(natDGCoeff U V).tower.H0` iff its components at the
   generators `gen i` are coboundaries of degree-`-1` elements in `C'(U(gen i), V(gen i))`. -/
theorem master_rigid_H0_classification (M : DGHullMoritaMaster C C' I)
    (hneg : (natCoeff M.generatorsLinear (M.U.restrict M.hullPkg.gen)
      (M.V.restrict M.hullPkg.gen)).NegExact)
    [hP : ∀ i j : I, Module.Projective k (C.Hom (M.hullPkg.gen i) (M.hullPkg.gen j)).V] :
    (∀ {n : ℤ}, n < 0 → ∀ c : (natDGCoeff M.U M.V).tower.Cohomology n, c = 0) ∧
    (∀ (η : StrictNatTrans M.U M.V), StrictNatTrans.toTowerH0 η = 0 ↔
      ∀ i, ∃ y ∈ (C'.Hom (M.U.obj (M.hullPkg.gen i)) (M.V.obj (M.hullPkg.gen i))).hPart (-1),
        (C'.Hom (M.U.obj (M.hullPkg.gen i)) (M.V.obj (M.hullPkg.gen i))).d y =
          η.app (M.hullPkg.gen i)) := by
  let N := natCoeff M.generatorsLinear (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen)
  let R : RigidSplitGeneratorsPackage (C.full M.hullPkg.gen).toLin I :=
    { toSplitGeneratorsMoritaPackage :=
        SplitGeneratorsMoritaPackage.ofLinearDGCat M.generatorsLinear
          (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen) id
          (fun i => Split.refl (C.full M.hullPkg.gen).units id i)
      negExact := hneg
      homProjective := hP }
  refine ⟨fun {n} hn c => ?_, fun η => ?_⟩
  · exact (M.masterEquiv n).injective
      ((R.cohomology_eq_zero_of_neg hn (M.masterEquiv n c)).trans
        (LinearMap.map_zero (M.masterEquiv n).toLinearMap).symm)
  · rw [M.hullPkg.strictNatTrans_eq_zero_iff_restrict η, M.linearCmp.strictNatTrans_eq_zero_iff]
    let dgCyc :
        (natDGCoeff (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen)).tower.cycles 0 :=
      ⟨(η.restrict M.hullPkg.gen).toTot,
        Submodule.mem_inf.mpr ⟨(η.restrict M.hullPkg.gen).toTot_mem,
          LinearMap.mem_ker.mpr (η.restrict M.hullPkg.gen).toTot_D⟩⟩
    let φ : N.tower.cycles 0 :=
      ((natDGCoeff (M.U.restrict M.hullPkg.gen) (M.V.restrict M.hullPkg.gen)).towerMap
        M.generatorsLinear.degree0).cyclesMap 0 dgCyc
    change N.tower.classOf φ = 0 ↔ _
    exact R.classOf_eq_zero_iff_generators φ

/-- **Master Theorem #5 (Bilinear perfect-hull master constructor)**: given two perfect-hull
packages with linear generators on `C₁` and `C₂`, any bilinear dg functors
`U₂ V₂ : C₁.tensor C₂ → C'` inherit a complete `DGHullMoritaMaster` on `C₁.tensor C₂` indexed by
`I₁ × I₂`. -/
def masterBilinear {C₁ C₂ : DGCat k} {I₁ I₂ : Type}
    (H₁ : DGHullMoritaPackage C₁ I₁) (H₂ : DGHullMoritaPackage C₂ I₂)
    (h₁ : (C₁.full H₁.gen).IsLinear) (h₂ : (C₂.full H₂.gen).IsLinear)
    (U₂ V₂ : DGFunctor (C₁.tensor C₂) C') :
    DGHullMoritaMaster (C₁.tensor C₂) C' (I₁ × I₂) where
  hullPkg := H₁.tensor H₂
  U := U₂
  V := V₂
  generatorsLinear := isLinear_full_tensor h₁ h₂

end DGHullMoritaMaster

/-! ### Flagship Master Package #2: `DGHullMoritaQuasiIsoMaster` -/

/-- **Master Generator-Checked Bimodule Quasi-Isomorphism & Morita-Descent Assembly**:
packages a perfect hull `hullPkg : DGHullMoritaPackage C I` together with a strict dg bimodule
morphism `Φ : Bimodule.Hom P Q` whose components on generator pairs are quasi-isomorphisms. -/
structure DGHullMoritaQuasiIsoMaster {C : DGCat k} {I : Type}
    (P Q : Bimodule C C) where
  /-- Perfect-hull Morita package for `C`. -/
  hullPkg : DGHullMoritaPackage C I
  /-- The underlying strict bimodule morphism `P → Q`. -/
  hom : Bimodule.Hom P Q
  /-- Generator-level objectwise quasi-isomorphism hypothesis. -/
  genQuasiIso : ∀ i j, (hom.app (hullPkg.gen i) (hullPkg.gen j)).QuasiIso

namespace DGHullMoritaQuasiIsoMaster

variable {C : DGCat k} {I : Type} {P Q : Bimodule C C}

/-- **Master Theorem #6 (End-to-end field Morita descent, regrading, diagonal, and twisted-cone
coherence)**: over a field `K`, a generator-checked strict bimodule quasi-isomorphism
`Ω : DGHullMoritaQuasiIsoMaster P Q` simultaneously yields:
1. a full-hull `DGBimoduleQuasiIsoPackage P Q` (isomorphism on `Tower.Cohomology n` for all `n`);
2. strict commutation with perfect-hull restriction `hullPkg.bimoduleEquiv`;
3. strict compatibility with `Bimodule.Hom.diagonalToTowerH0`;
4. strict commutation with any objectwise shift regrading `regradeCohomologyEquiv` (`DGShift`);
5. uniform cone nilpotency bound `2 * s + 3` and twisted-cone equivalence naturality (`DGConeNil`)
   for every cone between generators. -/
theorem master_field_morita_descent {K : Type} [Field K] {C : DGCat K} {I : Type}
    {P Q : Bimodule C C} (Ω : DGHullMoritaQuasiIsoMaster (C := C) (I := I) P Q)
    (n : ℤ) (c : P.toDGCoeff.tower.Cohomology n)
    (Ψ : Bimodule.Hom (Bimodule.diagonal C) P) (shift : C.Obj → ℤ)
    {i₁ i₂ : I} {cObj : C.Obj}
    (H : C.toDGLin.Cone C.units (Ω.hullPkg.gen i₁) (Ω.hullPkg.gen i₂) cObj)
    (x : (P.toDGCoeff.restrict (Cone.obj cObj Ω.hullPkg.gen)).tower.Cohomology n)
    (s : ℕ) :
    let W := Ω.hullPkg.bimoduleQuasiIsoOfGeneratorsField Ω.hom Ω.genQuasiIso
    let Pcone := DGConeNilPackage.ofBimodule P H
    let Qcone := DGConeNilPackage.ofBimodule Q H
    (Ω.hullPkg.bimoduleEquiv Q n (W.cohomologyEquiv n c) =
        (bimoduleHomRestrictFull Ω.hom Ω.hullPkg.gen).toTowerMap.cohomology n
          (Ω.hullPkg.bimoduleEquiv P n c)) ∧
      (W.h0Equiv Ψ.diagonalToTowerH0 = (Ω.hom.comp Ψ).diagonalToTowerH0) ∧
      (regradeCohomologyEquiv Q.toDGCoeff shift n (W.cohomologyEquiv n c) =
        (dgCoeffHomRegrade Ω.hom.toDGCoeffHom shift).toTowerMap.cohomology n
          (regradeCohomologyEquiv P.toDGCoeff shift n c)) ∧
      (Qcone.cohomologyEquiv n
          ((Ω.hom.toDGCoeffHom.restrict (Cone.obj cObj Ω.hullPkg.gen)).toTowerMap.cohomology n x) =
        (Ω.hom.toDGCoeffHom.restrict Ω.hullPkg.gen).toTowerMap.cohomology n
          (Pcone.cohomologyEquiv n x)) ∧
      ((P.toDGCoeff.restrict (Cone.obj cObj Ω.hullPkg.gen)).tower.pertImage
        ((P.toDGCoeff.restrict (Cone.obj cObj Ω.hullPkg.gen)).htpyCol H.splitOption)
        (P.toDGCoeff.coneDefect H) (2 * s + 3) s = ⊥) := by
  intro W Pcone Qcone
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact W.restrict_comm Ω.hullPkg.gen n c
  · exact W.h0Equiv_diagonalToTowerH0 Ψ
  · exact regradeCohomologyEquiv_natural Ω.hom.toDGCoeffHom shift n c
  · exact Pcone.natural_of_hom Qcone Ω.hom.toDGCoeffHom n x
  · exact Pcone.nilpotencyBound s le_rfl

/-- **Master Theorem #7 (Ring-level linear-projective Morita descent)**: over any commutative ring
`k`, if `(C.full gen).IsLinear` with projective generator Homs, then a generator-checked
`DGHullMoritaQuasiIsoMaster P Q` upgrades to a full-hull `DGBimoduleQuasiIsoPackage P Q`
commuting with restriction to `gen`, `diagonalToTowerH0`, and objectwise regrading. -/
theorem master_linear_morita_descent (Ω : DGHullMoritaQuasiIsoMaster (C := C) (I := I) P Q)
    (hι : (C.full Ω.hullPkg.gen).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (Ω.hullPkg.gen i) (Ω.hullPkg.gen j)).V]
    (n : ℤ) (c : P.toDGCoeff.tower.Cohomology n)
    (Ψ : Bimodule.Hom (Bimodule.diagonal C) P) (shift : C.Obj → ℤ) :
    let W := Ω.hullPkg.bimoduleQuasiIsoOfGeneratorsLinear Ω.hom hι Ω.genQuasiIso
    (Ω.hullPkg.bimoduleEquiv Q n (W.cohomologyEquiv n c) =
        (bimoduleHomRestrictFull Ω.hom Ω.hullPkg.gen).toTowerMap.cohomology n
          (Ω.hullPkg.bimoduleEquiv P n c)) ∧
      (W.h0Equiv Ψ.diagonalToTowerH0 = (Ω.hom.comp Ψ).diagonalToTowerH0) ∧
      (regradeCohomologyEquiv Q.toDGCoeff shift n (W.cohomologyEquiv n c) =
        (dgCoeffHomRegrade Ω.hom.toDGCoeffHom shift).toTowerMap.cohomology n
          (regradeCohomologyEquiv P.toDGCoeff shift n c)) := by
  intro W
  exact ⟨W.restrict_comm Ω.hullPkg.gen n c, W.h0Equiv_diagonalToTowerH0 Ψ,
    regradeCohomologyEquiv_natural Ω.hom.toDGCoeffHom shift n c⟩

end DGHullMoritaQuasiIsoMaster

end MasterAssembly

end ExoticS4.Strict.DGHullMoritaTowerAssembly
