module

public import ExoticS4.Lib.Gluing.SweepAlgebra.CollisionFiltration
public import ExoticS4.Lib.Gluing.SweepAlgebra.CollisionReduction
public import ExoticS4.Lib.Gluing.SweepAlgebra.CollisionCompletion
public import ExoticS4.Lib.Gluing.SweepAlgebra.Localization
public import ExoticS4.Lib.Gluing.SweepAlgebra.FractionActions
public import ExoticS4.Lib.Gluing.SweepAlgebra.PolynomialComparison
public import ExoticS4.Lib.Gluing.SweepAlgebra.Width
public import ExoticS4.Lib.Gluing.SweepAlgebra.PassageCone
public import ExoticS4.Lib.Gluing.SweepAlgebra.Pole
public import ExoticS4.Lib.Gluing.SweepAlgebra.WeightChange
public import ExoticS4.Lib.Gluing.SweepAlgebra.CapCompression
public import ExoticS4.Lib.Gluing.SweepAlgebra.WidthRegularization

/-!
# Collision filtration, commuting-end localization, cap compression, and width regularization

Unifies the twelve pure-library modules of `ExoticS4/Lib/Gluing/SweepAlgebra/` covering
Paper F §§3.5–3.6, 4.1–4.2, 4.4, and 5.2–5.3 (l.2122–2171, 2288–2386, 2472–2496, 2524–2546,
2805–2933, 3061–3079, 3125–3179):

1. **`CollisionFiltrationCompletionPackage`** (`CollisionFiltration`, `CollisionReduction`,
   `CollisionCompletion`, `WeightChange`):
   Packages the monic collision filtration (`collisionLayer_shortExact`, `collision_product_isIso`,
   `collision_recover_at_center`), functorial divisibility reductions (`collisionReduceAlg`),
   thick-subcategory nilpotent reduction (`collision_pow_mem_thick`,
   `collision_monic_list_mem_thick`, `mem_iff_trW_of_nilpotent`), bigraded complex cone detection
   and localization-away preservation, mixed-weight corrections (`exists_red_correction`,
   `red_class_unique`, `mixed_projector`), and ordered collision completion / coprime Laurent
   bijectivity (`orderedLaurent_coprime_injective`, `orderedLaurent_coprime_surjective`,
   `geomSeriesInv`).
2. **`CommutingEndLocalizationPackage`** (`Localization`, `FractionActions`,
   `PolynomialComparison`):
   Packages elementwise geometric-series invertibility and explicit inverse formulas
   (`isUnit_one_sub`, `isUnit_unit_sub`), the locally nilpotent scalar ideal and polynomial
   end-difference local nilpotence (`polynomial_difference_locallyNilpotent`), and symmetric
   left/right localized-module equivalence (`isLocalizedModule_right_of_left`).
3. **`FilteredBarCapCompressionPackage`** (`CapCompression`, `Width`):
   Packages `FilteredBarEnd` algebra, bar-length subcomplexes and associated-graded identifications
   (`barSubcomplexBelow`, `barAssociatedGraded`, `barAssociatedGradedCohomologyEquiv`), the
   monotone exhaustive cohomology `LengthFiltration`, left/right bar-end unit equivalence and
   two-sided explicit geometric inverses (`isUnit_evalBarEndLeft_iff_right`,
   `evalBarEndRight_inv_eq_geom_sum`), canonical localized bar cohomology equivalence
   (`localizedBarCohomologyEquiv_mkLinearMap`), and direct conversion to
   `CommutingEndLocalizationPackage`.
4. **`PoleBoundWidthRegularizationPackage`** (`Pole`, `PassageCone`, `Width`,
   `WidthRegularization`):
   Packages pole-series leading coefficients and residue constancy tests
   (`PoleSeries.leading_mul_unit_mod`, `residue_constant_test`), adjacent passage-cone
   factorization and multi-step chains (`PassageCone.upper_eq`, `passageCone_chain_mem_trW`),
   width-ideal invertibility (`bijective_smul_of_unit_mod`, `widthIdeal_mono`), and paired
   balanced-sweep width regularization (`isUnit_pairedBalancedSweep_sub_filtrationLowering`,
   `width_regularization_paired_unit`).
5. **Combined assembly theorems:**
   Connects all four packages across bar-cohomology localization with paired-sweep regularization,
   collision-completion pole-series transport, linear-passage clearing at collision orders, and the
   combined Paper F §§3.5, 4.4, 5.3 statements.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra.CollisionWidthCapAssembly

open Polynomial CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MonoidalCategory DGCat GComplex TensorProduct
open ExoticS4.SweepAlgebra

/-! ## Section 1: Collision filtration, nilpotent reduction, weight changes, and completion -/

section CollisionFiltrationCompletion

universe u v

/-! ### Functoriality of divisibility reductions and mixed-weight corrections -/

section AlgebraicPrelims

variable {R : Type*} [CommRing R]

/-- Reducing modulo the same divisor `p` is the identity `R[X]`-algebra homomorphism. -/
theorem collisionReduceAlg_refl (p : R[X]) :
    collisionReduceAlg (dvd_refl p) = AlgHom.id R[X] (CollisionQuotient p) := by
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Divisibility reductions compose functorially along `r ∣ q ∣ p`. -/
theorem collisionReduceAlg_comp {p q r : R[X]} (hqr : r ∣ q) (hpq : q ∣ p) :
    (collisionReduceAlg hqr).comp (collisionReduceAlg hpq) =
      collisionReduceAlg (hqr.trans hpq) := by
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- `collisionLayerOut w p` agrees as an `R[X]`-linear map with `collisionReduceAlg` for
`w ∣ w * p` (F l.2530–2533). -/
theorem collisionLayerOut_eq_collisionReduceAlg (w p : R[X]) :
    collisionLayerOut w p = (collisionReduceAlg (dvd_mul_right w p)).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Two-step monic product short exact sequence for arbitrary powers `w ^ m` and `w ^ n`
(F l.2530–2533). -/
theorem collisionLayer_pow_shortExact {w : R[X]} (hw : w.Monic) (m n : ℕ) :
    (collisionLayer (w ^ m) (w ^ n)).ShortExact :=
  collisionLayer_shortExact (hw.pow m) (w ^ n)

/-- Product of a list of pairwise-commuting idempotents is idempotent, extending
`WeightChange.mixed_projector` to arbitrary finite collections of disk charts (F l.2302–2327). -/
theorem mixed_projector_listProd {A : Type*} [Ring A] :
    ∀ (ps : List A), (∀ p ∈ ps, IsIdempotentElem p) →
      (∀ p ∈ ps, ∀ q ∈ ps, Commute p q) → IsIdempotentElem ps.prod
  | [], _, _ => by simp [IsIdempotentElem]
  | p :: qs, hid, hcomm => by
    rw [List.prod_cons]
    have hp : IsIdempotentElem p := hid p List.mem_cons_self
    have hq : IsIdempotentElem qs.prod :=
      mixed_projector_listProd qs
        (fun x hx => hid x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hc : Commute p qs.prod :=
      Commute.list_prod_right qs p fun q hq' =>
        hcomm p List.mem_cons_self q (List.mem_cons_of_mem _ hq')
    exact mixed_projector hp hq hc

/-- Product of a `Fin k`-indexed family of pairwise-commuting idempotents is idempotent
(F l.2302–2327). -/
theorem mixed_projector_finProd {A : Type*} [Ring A] {k : ℕ} (p : Fin k → A)
    (hid : ∀ i, IsIdempotentElem (p i)) (hcomm : ∀ i j, Commute (p i) (p j)) :
    IsIdempotentElem (List.ofFn p).prod := by
  refine mixed_projector_listProd (List.ofFn p) ?_ ?_
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hid i
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hcomm i j

/-- Mixed-weight correction and projector data packaging Paper F §§3.6, 4.1–4.2
(l.2161–2166, 2302–2327, 2376–2386). -/
structure MixedWeightCorrectionData (R : Type*) [CommRing R] (I J : Type*)
    (H : Type*) [AddCommGroup H] where
  /-- Assignment of collision centers to color indices. -/
  centerOf : I → J
  /-- Values of the collision centers in the base ring `R`. -/
  centerVal : J → R
  /-- Absence of two-torsion on the homology group `H`. -/
  twoTorsionFree : Function.Injective (fun x : H => x + x)

namespace MixedWeightCorrectionData

variable {R I J H : Type*} [CommRing R] [AddCommGroup H]

/-- Existence and uniqueness of the red correction class for every two-divisible blue homology
class (combining `exists_red_correction` and `red_class_unique`, F l.2376–2386). -/
theorem exists_unique_red_correction (D : MixedWeightCorrectionData R I J H)
    (b : H) (hb : ∃ c : H, c + c = b) :
    ∃! r : H, b + (r + r) = 0 := by
  obtain ⟨r, hr⟩ := exists_red_correction b hb
  exact ⟨r, hr, fun s hs => red_class_unique D.twoTorsionFree b s r hs hr⟩

/-- Red corrections are additive in the blue homology class. -/
theorem red_correction_add (D : MixedWeightCorrectionData R I J H) {b₁ b₂ r₁ r₂ r₁₂ : H}
    (h₁ : b₁ + (r₁ + r₁) = 0) (h₂ : b₂ + (r₂ + r₂) = 0)
    (h₁₂ : (b₁ + b₂) + (r₁₂ + r₁₂) = 0) : r₁₂ = r₁ + r₂ := by
  refine red_class_unique D.twoTorsionFree (b₁ + b₂) r₁₂ (r₁ + r₂) h₁₂ ?_
  calc (b₁ + b₂) + (r₁ + r₂ + (r₁ + r₂))
      = (b₁ + (r₁ + r₁)) + (b₂ + (r₂ + r₂)) := by abel
    _ = 0 + 0 := by rw [h₁, h₂]
    _ = 0 := add_zero 0

/-- Negating the blue class negates its unique red correction. -/
theorem red_correction_neg (D : MixedWeightCorrectionData R I J H) {b r r' : H}
    (hr : b + (r + r) = 0) (hr' : (-b) + (r' + r') = 0) : r' = -r := by
  refine red_class_unique D.twoTorsionFree (-b) r' (-r) hr' ?_
  calc (-b) + (-r + -r) = -(b + (r + r)) := by abel
    _ = -0 := by rw [hr]
    _ = 0 := neg_zero

/-- The weight-substitution endomorphism `collision D.centerOf D.centerVal` on
`MvPolynomial I R`. -/
def subst (D : MixedWeightCorrectionData R I J H) : MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  collision D.centerOf D.centerVal

/-- Under `D.subst`, differences of variables sharing a collision center remain pure increment
differences (F l.2161–2166). -/
theorem subst_same_center (D : MixedWeightCorrectionData R I J H) {i j : I}
    (h : D.centerOf i = D.centerOf j) :
    D.subst (MvPolynomial.X i - MvPolynomial.X j) = MvPolynomial.X i - MvPolynomial.X j :=
  collision_same_center D.centerOf D.centerVal i j h

/-- Under `D.subst`, any difference of variables `X i - X j` expands as the center difference
plus the increment difference. -/
theorem subst_diff (D : MixedWeightCorrectionData R I J H) (i j : I) :
    D.subst (MvPolynomial.X i - MvPolynomial.X j) =
      MvPolynomial.C (D.centerVal (D.centerOf i) - D.centerVal (D.centerOf j)) +
        (MvPolynomial.X i - MvPolynomial.X j) := by
  simp only [subst, map_sub, collision_X, map_sub]
  ring

/-- Evaluating a substituted weight difference in any `R`-algebra where the increment difference
is nilpotent yields a unit whenever the center difference is a unit (F l.2131–2166). -/
theorem isUnit_eval_subst_diff (D : MixedWeightCorrectionData R I J H)
    {A : Type*} [CommRing A] [Algebra R A]
    (inc : I → A) {i j : I}
    (hu : IsUnit (D.centerVal (D.centerOf i) - D.centerVal (D.centerOf j)))
    (hnil : IsNilpotent (inc i - inc j)) :
    IsUnit (MvPolynomial.aeval inc (D.subst (MvPolynomial.X i - MvPolynomial.X j))) := by
  simp only [D.subst_diff i j, map_add, MvPolynomial.aeval_C, map_sub,
    MvPolynomial.aeval_X]
  rw [← map_sub]
  exact unit_add_increment _ _ (hu.map (algebraMap R A)) hnil

/-- Explicit finite-order inverse of an evaluated substituted weight difference once the normalized
increment vanishes at order `n` (combining `collision` and `finite_order_inverse`,
F l.2161–2166). -/
theorem eval_subst_diff_mul_geom (D : MixedWeightCorrectionData R I J H)
    {A : Type*} [CommRing A] [Algebra R A]
    (inc : I → A) {i j : I} (u : Rˣ)
    (hu : (u : R) = D.centerVal (D.centerOf i) - D.centerVal (D.centerOf j))
    (n : ℕ)
    (hn : (-(algebraMap R A (↑u⁻¹ : R) * (inc i - inc j))) ^ n = 0) :
    MvPolynomial.aeval inc (D.subst (MvPolynomial.X i - MvPolynomial.X j)) *
      (algebraMap R A (↑u⁻¹ : R) *
        ∑ k ∈ Finset.range n, (-(algebraMap R A (↑u⁻¹ : R) * (inc i - inc j))) ^ k) = 1 := by
  simp only [D.subst_diff i j, map_add, MvPolynomial.aeval_C, map_sub,
    MvPolynomial.aeval_X]
  rw [← map_sub, ← hu]
  let ε : A := -(algebraMap R A (↑u⁻¹ : R) * (inc i - inc j))
  have hfac : (algebraMap R A (u : R) + (inc i - inc j)) * algebraMap R A (↑u⁻¹ : R) = 1 - ε := by
    dsimp only [ε]
    rw [add_mul, ← map_mul, Units.mul_inv, map_one, sub_neg_eq_add, mul_comm (inc i - inc j)]
  rw [← mul_assoc, hfac]
  exact finite_order_inverse ε n hn

end MixedWeightCorrectionData

end AlgebraicPrelims

/-! ### Bigraded complex nilpotent reduction and localization-away bridge -/

section GComplexBridge

variable {k : Type} [CommRing k]

/-- Combining nilpotent cone detection with localization away from `s : k`: if `A` carries a
locally nilpotent chain endomorphism `ε` whose cone is acyclic, then `A ⊗ Localization.Away s`
is acyclic (F l.2131–2171). -/
theorem tensor_localizationAway_acyclic_of_cone_acyclic {A : GComplex k} (ε : GComplex.Hom A A)
    (hnil : ∀ ξ : A.H, ∃ n : ℕ, (ε.mapH ^ n) ξ = 0)
    (hcone : (GComplex.cone ε).Acyclic) (s : k) :
    (A.tensor (GComplex.ofModule (k := k) (Localization.Away s))).Acyclic :=
  tensor_localizationAway_acyclic A s
    (acyclic_of_cone_acyclic_of_locallyNilpotent ε hnil hcone)

/-- Combining nilpotent cone detection of quasi-isomorphisms with localization away from `s : k`:
if `f : A → B` commutes with finite-order nilpotent `εA, εB` and induces a quasi-isomorphism on
cones `cone εA → cone εB`, then `f ⊗ id_{Localization.Away s}` is a quasi-isomorphism
(F l.2131–2171). -/
theorem tensor_localizationAway_quasiIso_of_coneMap_nilpotent {A B : GComplex k}
    (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f)
    (n : ℕ) (hA : εA.f ^ n = 0) (hB : εB.f ^ n = 0)
    (hcone : (coneMap εA εB f hcomm).QuasiIso) (s : k) :
    (tensorLocalizationAwayMap f s).QuasiIso :=
  tensor_localizationAway_quasiIso f s
    ((quasiIso_iff_coneMap_quasiIso_of_nilpotent εA εB f hcomm n hA hB).mpr hcone)

/-- Locally nilpotent version of `tensor_localizationAway_quasiIso_of_coneMap_nilpotent`
(F l.2131–2171). -/
theorem tensor_localizationAway_quasiIso_of_coneMap_locallyNilpotent {A B : GComplex k}
    (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f)
    (hA : ∀ a : A.V, ∃ n : ℕ, (εA.f ^ n) a = 0)
    (hB : ∀ b : B.V, ∃ n : ℕ, (εB.f ^ n) b = 0)
    (hcone : (coneMap εA εB f hcomm).QuasiIso) (s : k) :
    (tensorLocalizationAwayMap f s).QuasiIso :=
  tensor_localizationAway_quasiIso f s
    ((quasiIso_iff_coneMap_quasiIso_of_locallyNilpotent εA εB f hcomm hA hB).mpr hcone)

end GComplexBridge

/-! ### `CollisionFiltrationCompletionPackage` -/

/-- Unified package for a monic collision divisor `p : S[X]` and a triangulated comparison
`η : F ⟶ G` on `DerivedCategory (ModuleCat S[X])`, assembling:
- the monic short exact filtration (`collisionLayer_shortExact`),
- finite-order product and power isomorphisms (`collision_product_isIso`, `collision_pow_isIso`),
- natural inverse recovery (`collision_recover_dvd`, `collision_recover_at_center`),
- thick-subcategory nilpotent detection (`collision_pow_mem_thick`,
  `collision_monic_list_mem_thick`),
- ordered formal completion and coprime Laurent localization (`OrderedCompletion`,
  `OrderedLaurent`, `orderedLaurent_coprime_injective`, `orderedLaurent_coprime_surjective`)
(Paper F §§3.5–3.6, l.2122–2171, 2524–2546). -/
structure CollisionFiltrationCompletionPackage (S : Type u) [CommRing S]
    [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]
    (D : Type*) [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [IsTriangulated D] where
  /-- Source triangulated base-change functor. -/
  F : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D
  /-- Target triangulated base-change functor. -/
  G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D
  /-- Shift commutation for `F`. -/
  commShiftF : F.CommShift ℤ
  /-- Shift commutation for `G`. -/
  commShiftG : G.CommShift ℤ
  /-- Triangulated structure for `F`. -/
  triangulatedF : F.IsTriangulated
  /-- Triangulated structure for `G`. -/
  triangulatedG : G.IsTriangulated
  /-- The natural comparison transformation `η : F ⟶ G`. -/
  η : F ⟶ G
  /-- Shift commutation for `η`. -/
  commShiftEta : NatTrans.CommShift η ℤ
  /-- The monic collision divisor `p : S[X]`. -/
  p : S[X]
  /-- Monicity of `p` (allowing repeated centers and base rings with zero divisors). -/
  hp : p.Monic
  /-- Invertibility of `η` on the reduced collision fibre `collisionFibre p`. -/
  isoReduced : IsIso (η.app (collisionFibre p))

namespace CollisionFiltrationCompletionPackage

variable {S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D]
  (P : CollisionFiltrationCompletionPackage S D)

/-- Every successive monic layer `0 → S[X]/(p^n) → S[X]/(p^(n+1)) → S[X]/(p) → 0` is short exact
(F l.2530–2533). -/
theorem layerShortExact (n : ℕ) :
    (collisionLayer P.p (P.p ^ n)).ShortExact :=
  collisionLayer_shortExact P.hp (P.p ^ n)

/-- Every intermediate power layer `collisionLayer (p ^ m) (p ^ n)` is short exact. -/
theorem layerPowShortExact (m n : ℕ) :
    (collisionLayer (P.p ^ m) (P.p ^ n)).ShortExact :=
  collisionLayer_pow_shortExact P.hp m n

/-- `η` is an isomorphism at every finite collision order `p ^ n` (F l.2131–2152). -/
theorem powIsIso (n : ℕ) : IsIso (P.η.app (collisionFibre (P.p ^ n))) := by
  let _ := P.commShiftF
  let _ := P.commShiftG
  let _ := P.triangulatedF
  let _ := P.triangulatedG
  let _ := P.commShiftEta
  exact collision_pow_isIso P.η P.hp P.isoReduced n

/-- Canonical derived isomorphism `F(S[X]/(p^n)) ≅ G(S[X]/(p^n))` at order `n`. -/
def levelIso (n : ℕ) :
    P.F.obj (collisionFibre (P.p ^ n)) ≅ P.G.obj (collisionFibre (P.p ^ n)) := by
  letI := P.powIsIso n
  exact asIso (P.η.app (collisionFibre (P.p ^ n)))

/-- Extending the comparison by an additional monic factor `w` on which `η` is invertible yields
an isomorphism on `w * p ^ n` for every `n : ℕ` (F l.2132–2136, 2530–2534). -/
theorem extend_monic_isIso {w : S[X]} (hw : w.Monic)
    (hwIso : IsIso (P.η.app (collisionFibre w))) (n : ℕ) :
    IsIso (P.η.app (collisionFibre (w * P.p ^ n))) := by
  let _ := P.commShiftF
  let _ := P.commShiftG
  let _ := P.triangulatedF
  let _ := P.triangulatedG
  let _ := P.commShiftEta
  exact collision_product_isIso P.η hw (P.powIsIso n) hwIso

/-- Extending by a list of centers on which `η` is invertible on `X - C z` gives an isomorphism
on the combined product with `p ^ n` (F l.2524–2543). -/
theorem extend_centers_isIso (centers : List S)
    (hcenters : ∀ z ∈ centers, IsIso (P.η.app (collisionFibre (X - C z)))) (n : ℕ) :
    IsIso (P.η.app (collisionFibre ((centers.map (fun z => X - C z)).prod * P.p ^ n))) := by
  let _ := P.commShiftF
  let _ := P.commShiftG
  let _ := P.triangulatedF
  let _ := P.triangulatedG
  let _ := P.commShiftEta
  have hlist := collision_list_isIso P.η centers hcenters
  have hmonic : (centers.map (fun z => X - C z)).prod.Monic := by
    clear hcenters hlist
    induction centers with
    | nil => exact monic_one
    | cons z zs ih => exact (monic_X_sub_C z).mul ih
  exact collision_product_isIso P.η hmonic (P.powIsIso n) hlist

/-- Canonical derived-category truncation morphism `collisionFibre (p^n) ⟶ collisionFibre (p^m)`
for `m ≤ n`. -/
def truncMor {m n : ℕ} (h : m ≤ n) :
    collisionFibre (P.p ^ n) ⟶ collisionFibre (P.p ^ m) :=
  (DerivedCategory.singleFunctor _ 0).map
    (ModuleCat.ofHom (collisionReduceAlg (pow_dvd_pow P.p h)).toLinearMap)

/-- Truncation from level `n` to level `n` is the identity morphism. -/
theorem truncMor_refl (n : ℕ) : P.truncMor (le_refl n) = 𝟙 (collisionFibre (P.p ^ n)) := by
  unfold truncMor
  have h : (collisionReduceAlg (pow_dvd_pow P.p (le_refl n))).toLinearMap = LinearMap.id := by
    rw [collisionReduceAlg_refl]
    rfl
  rw [h]
  exact (DerivedCategory.singleFunctor _ 0).map_id _

/-- Truncation morphisms compose along `l ≤ m ≤ n`. -/
theorem truncMor_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    P.truncMor hmn ≫ P.truncMor hlm = P.truncMor (hlm.trans hmn) := by
  unfold truncMor
  rw [← Functor.map_comp]
  congr 1
  exact ModuleCat.hom_ext <| by
    change ((collisionReduceAlg (pow_dvd_pow P.p hlm)).comp
      (collisionReduceAlg (pow_dvd_pow P.p hmn))).toLinearMap = _
    rw [collisionReduceAlg_comp]
    rfl

/-- Inverse recovery commutes with every truncation morphism `m ≤ n` (F l.2139–2155). -/
theorem recover_trunc {m n : ℕ} (h : m ≤ n) :
    P.G.map (P.truncMor h) ≫ (P.levelIso m).inv =
      (P.levelIso n).inv ≫ P.F.map (P.truncMor h) := by
  let _ := P.powIsIso n
  let _ := P.powIsIso m
  exact collision_recover_dvd P.η (pow_dvd_pow P.p h)

/-- When a linear center `X - C z` is adjoined on top of `p ^ n`, recovering a cleared class and
reducing at `z` commute (via `collision_recover_at_center`, F l.2530–2546, 2814–2827). -/
theorem recover_at_center (z : S) (hz : IsIso (P.η.app (collisionFibre (X - C z)))) (n : ℕ) :
    letI := P.commShiftF
    letI := P.commShiftG
    letI := P.triangulatedF
    letI := P.triangulatedG
    letI := P.commShiftEta
    letI := collision_product_isIso P.η (monic_X_sub_C z) (P.powIsIso n) hz
    let reduce := (DerivedCategory.singleFunctor _ 0).map
      (ModuleCat.ofHom (collisionLayerOut (X - C z) (P.p ^ n)))
    P.G.map reduce ≫ inv (P.η.app (collisionFibre (X - C z))) =
      inv (P.η.app (collisionFibre ((X - C z) * P.p ^ n))) ≫ P.F.map reduce := by
  let _ := P.commShiftF
  let _ := P.commShiftG
  let _ := P.triangulatedF
  let _ := P.triangulatedG
  let _ := P.commShiftEta
  exact collision_recover_at_center P.η z (P.p ^ n) (P.powIsIso n) hz

/-- Canonical bijection on the inverse limits of morphism sets out of any test object `T : D`
(via `collisionInverseLimitEquiv`, F l.2139–2171). -/
def inverseLimitEquiv (T : D) :
    { f : ∀ n : ℕ, T ⟶ P.F.obj (collisionFibre (P.p ^ n)) //
        ∀ n, f (n + 1) ≫ P.F.map ((DerivedCategory.singleFunctor _ 0).map
          (ModuleCat.ofHom (collisionTrunc P.p n).toLinearMap)) = f n } ≃
    { g : ∀ n : ℕ, T ⟶ P.G.obj (collisionFibre (P.p ^ n)) //
        ∀ n, g (n + 1) ≫ P.G.map ((DerivedCategory.singleFunctor _ 0).map
          (ModuleCat.ofHom (collisionTrunc P.p n).toLinearMap)) = g n } := by
  letI := P.commShiftF
  letI := P.commShiftG
  letI := P.triangulatedF
  letI := P.triangulatedG
  letI := P.commShiftEta
  exact collisionInverseLimitEquiv P.η P.hp P.isoReduced T

/-- Split mixed summand isomorphism at finite order `n` via `collisionRetractIso`
(F l.2288–2293, 2314–2335). -/
def retractIso (n : ℕ) {U' V' : D}
    (old : Retract U' (P.F.obj (collisionFibre (P.p ^ n))))
    (added : Retract V' (P.G.obj (collisionFibre (P.p ^ n))))
    (h : CommSq (old.r ≫ old.i) (P.levelIso n).hom (P.levelIso n).hom (added.r ≫ added.i)) :
    U' ≅ V' :=
  collisionRetractIso (P.levelIso n) old added h

/-- Thick-subcategory membership extends from the reduced fibre `p` to every finite order `p ^ n`
(via `collision_pow_mem_thick`, F l.2131–2152). -/
theorem thick_pow (Q : ObjectProperty D)
    (hF : ExoticS4.Strict.LowerWidth.thick Q (P.F.obj (collisionFibre P.p))) (n : ℕ) :
    ExoticS4.Strict.LowerWidth.thick Q (P.F.obj (collisionFibre (P.p ^ n))) := by
  let _ := P.commShiftF
  let _ := P.triangulatedF
  exact collision_pow_mem_thick P.F Q P.hp hF n

/-- Thick-subcategory membership transfers between `F` and `G` at every finite order `n`. -/
theorem thick_pow_target (Q : ObjectProperty D)
    (hF : ExoticS4.Strict.LowerWidth.thick Q (P.F.obj (collisionFibre P.p))) (n : ℕ) :
    ExoticS4.Strict.LowerWidth.thick Q (P.G.obj (collisionFibre (P.p ^ n))) :=
  (ExoticS4.Strict.LowerWidth.thick Q).prop_of_iso (P.levelIso n) (P.thick_pow Q hF n)

/-- Thick-subcategory membership for any finite list of monic collision factors (allowing
repeated centers) via `collision_monic_list_mem_thick` (F l.2131–2152). -/
theorem thick_monic_list (Q : ObjectProperty D) (ps : List S[X])
    (hmonic : ∀ q ∈ ps, q.Monic)
    (hmem : ∀ q ∈ ps, ExoticS4.Strict.LowerWidth.thick Q (P.F.obj (collisionFibre q))) :
    ExoticS4.Strict.LowerWidth.thick Q (P.F.obj (collisionFibre ps.prod)) := by
  let _ := P.commShiftF
  let _ := P.triangulatedF
  exact collision_monic_list_mem_thick P.F Q ps hmonic hmem

/-- Nilpotent thick-subcategory detection on `P.F.obj (collisionFibre (P.p ^ n))`
(via `mem_iff_trW_of_nilpotent`, F l.2131–2152). -/
theorem mem_thick_iff_trW_of_nilpotent (Q : ObjectProperty D) (n m : ℕ)
    (t : End (P.F.obj (collisionFibre (P.p ^ n)))) (ht : t ^ m = 0) :
    ExoticS4.Strict.LowerWidth.thick Q (P.F.obj (collisionFibre (P.p ^ n))) ↔
      (ExoticS4.Strict.LowerWidth.thick Q).trW t.asHom :=
  mem_iff_trW_of_nilpotent (ExoticS4.Strict.LowerWidth.thick Q) t m ht

/-- `OrderedCompletion P.p` is `P.p`-adically complete (F l.2153–2171). -/
theorem completion_isAdicComplete :
    IsAdicComplete (Ideal.span {P.p}) (OrderedCompletion P.p) :=
  OrderedCompletion.isAdicComplete P.hp

/-- `OrderedCompletion P.p` embeds injectively into its ordered Laurent localization
`OrderedLaurent P.p` (F l.2153–2171). -/
theorem completion_to_laurent_injective :
    Function.Injective (algebraMap (OrderedCompletion P.p) (OrderedLaurent P.p)) :=
  orderedCompletion_to_orderedLaurent_injective P.hp

/-- For any coprime collision factor `q`, the ordered completion and ordered Laurent localization
both split bijectively into products, and `q` becomes a unit in `OrderedCompletion P.p`
(combining `OrderedCompletion.coprimeEquiv`, `orderedLaurent_coprime_injective`,
`orderedLaurent_coprime_surjective`, and `OrderedCompletion.isUnit_of_isCoprime`,
F l.2153–2171). -/
theorem coprime_completion_and_laurent_bijective {q : S[X]} (h : IsCoprime P.p q) :
    IsUnit (algebraMap S[X] (OrderedCompletion P.p) q) ∧
    Function.Bijective
      (AlgHom.prod (orderedLaurentRestrictLeft h) (orderedLaurentRestrictRight h)) ∧
    Nonempty (OrderedCompletion (P.p * q) ≃ₐ[S[X]]
      OrderedCompletion P.p × OrderedCompletion q) ∧
    Nonempty (OrderedLaurent (P.p * q) ≃ₐ[S[X]]
      OrderedLaurent P.p × OrderedLaurent q) :=
  ⟨OrderedCompletion.isUnit_of_isCoprime h,
   ⟨orderedLaurent_coprime_injective h, orderedLaurent_coprime_surjective h⟩,
   ⟨OrderedCompletion.coprimeEquiv h⟩,
   ⟨orderedLaurentCoprimeEquiv h⟩⟩

/-- For any positive multiplicity `k > 0`, both the ordered completion and ordered Laurent
localization of `P.p ^ k` are canonically isomorphic to those of `P.p` (F l.2153–2171). -/
theorem pow_completion_and_laurent_equiv {k : ℕ} (hk : 0 < k) :
    Nonempty (OrderedCompletion (P.p ^ k) ≃ₐ[S[X]] OrderedCompletion P.p) ∧
    Nonempty (OrderedLaurent (P.p ^ k) ≃ₐ[S[X]] OrderedLaurent P.p) :=
  ⟨⟨OrderedCompletion.powEquiv P.p hk⟩, ⟨orderedLaurentPowEquiv P.p hk⟩⟩

/-- At separated linear centers `P.p = X - C a` and `q = X - C b` with `u : Sˣ` satisfying
`(u : S) = a - b`, the factor `q` is coprime to `P.p`, has explicit geometric-series inverse
`OrderedCompletion.geomSeriesInv`, and induces bijective coprime Laurent splitting
(F l.2153–2171). -/
theorem separated_linear_center_splitting {a b : S} (u : Sˣ) (hu : (u : S) = a - b)
    (hp_eq : P.p = X - C a) :
    IsCoprime (X - C a) (X - C b) ∧
    algebraMap S[X] (OrderedCompletion (X - C a)) (X - C b) *
      OrderedCompletion.geomSeriesInv (X - C a) u = 1 ∧
    Function.Bijective
      (AlgHom.prod
        (orderedLaurentRestrictLeft (isCoprime_X_sub_C (hu ▸ u.isUnit)))
        (orderedLaurentRestrictRight (isCoprime_X_sub_C (hu ▸ u.isUnit)))) ∧
    IsIso (P.η.app (collisionFibre (X - C a))) := by
  have hcop : IsCoprime (X - C a) (X - C b) := isCoprime_X_sub_C (hu ▸ u.isUnit)
  refine ⟨hcop, OrderedCompletion.X_sub_C_mul_geomSeriesInv a b u hu,
    ⟨orderedLaurent_coprime_injective hcop, orderedLaurent_coprime_surjective hcop⟩, ?_⟩
  rw [← hp_eq]
  exact P.isoReduced

end CollisionFiltrationCompletionPackage

end CollisionFiltrationCompletion

/-! ## Section 2: Commuting-end localization and polynomial comparison -/

section CommutingEndLocalization

section EndomorphismGeomSeries

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Negating a locally nilpotent endomorphism preserves local nilpotence. -/
theorem locallyNilpotent_neg {N : Module.End R M}
    (hN : ∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) :
    ∀ x : M, ∃ n : ℕ, ((-N) ^ n) x = 0 := by
  intro x
  obtain ⟨n, hn⟩ := hN x
  refine ⟨n, ?_⟩
  rw [neg_pow, mul_apply_eq_comp, hn, map_zero]

/-- Elementwise geometric-series formula for the inverse of `1 - N` (F l.3173–3176):
whenever `u = 1 - N` as a unit of `Module.End R M` and `(N ^ n) x = 0`, we have
`u⁻¹ x = (∑ i < n, N ^ i) x`. -/
theorem isUnit_one_sub_inv_apply (N : Module.End R M) (u : (Module.End R M)ˣ)
    (hu : (u : Module.End R M) = 1 - N) {n : ℕ} {x : M} (hn : (N ^ n) x = 0) :
    (↑u⁻¹ : Module.End R M) x = (∑ i ∈ Finset.range n, N ^ i) x := by
  have hmul : (u : Module.End R M) ((∑ i ∈ Finset.range n, N ^ i) x) = x := by
    rw [hu]
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hn, sub_zero] using
      congrArg (fun f : Module.End R M => f x) (mul_neg_geom_sum N n)
  have hinv := congrArg (↑u⁻¹ : Module.End R M) hmul
  simpa only [← mul_apply_eq_comp, ← mul_assoc, Units.inv_mul, one_mul] using hinv.symm

/-- Elementwise geometric-series formula for the inverse of `L - N` when `L` is a unit commuting
with `N` (F l.3164–3176): if `V = L - N` and `(N ^ n) x = 0`, then
`V⁻¹ x = (∑ i < n, (L⁻¹ * N) ^ i) (L⁻¹ x)`. -/
theorem isUnit_unit_sub_inv_apply (L V : (Module.End R M)ˣ) (N : Module.End R M)
    (hcomm : Commute (L : Module.End R M) N)
    (hV : (V : Module.End R M) = (L : Module.End R M) - N)
    {n : ℕ} {x : M} (hn : (N ^ n) x = 0) :
    (↑V⁻¹ : Module.End R M) x =
      (∑ i ∈ Finset.range n, ((↑L⁻¹ : Module.End R M) * N) ^ i)
        ((↑L⁻¹ : Module.End R M) x) := by
  let Q : Module.End R M := (↑L⁻¹ : Module.End R M) * N
  have hcomm_inv : Commute (↑L⁻¹ : Module.End R M) N := hcomm.units_inv_left
  have hQ_pow : (Q ^ n) x = 0 := by
    rw [hcomm_inv.mul_pow, mul_apply_eq_comp, hn, map_zero]
  have hcomm_LQ : Commute (L : Module.End R M) Q := by
    change (L : Module.End R M) * ((↑L⁻¹ : Module.End R M) * N) =
      ((↑L⁻¹ : Module.End R M) * N) * (L : Module.End R M)
    rw [← mul_assoc, Units.mul_inv, one_mul, mul_assoc, ← hcomm.eq, ← mul_assoc,
      Units.inv_mul, one_mul]
  have hV_eq : (V : Module.End R M) = (L : Module.End R M) * (1 - Q) := by
    dsimp only [Q]
    rw [hV, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  have hprod : (V : Module.End R M) *
      ((∑ i ∈ Finset.range n, Q ^ i) * (↑L⁻¹ : Module.End R M)) = 1 - Q ^ n := by
    rw [hV_eq, mul_assoc, ← mul_assoc (1 - Q), mul_neg_geom_sum Q n, sub_mul, one_mul,
      mul_sub, Units.mul_inv, ← mul_assoc, (hcomm_LQ.pow_right n).eq, mul_assoc,
      Units.mul_inv, mul_one]
  have happly : (V : Module.End R M)
      (((∑ i ∈ Finset.range n, Q ^ i) * (↑L⁻¹ : Module.End R M)) x) = x := by
    have h1 := congrArg (fun f : Module.End R M => f x) hprod
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hQ_pow, sub_zero]
      using h1
  have hinv := congrArg (↑V⁻¹ : Module.End R M) happly
  simpa only [← mul_apply_eq_comp, ← mul_assoc, Units.inv_mul, one_mul] using hinv.symm

/-- Additive variant of `isUnit_one_sub`: `1 + N` is a unit whenever `N` is locally nilpotent. -/
theorem isUnit_one_add (N : Module.End R M)
    (hN : ∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) : IsUnit (1 + N) := by
  simpa only [sub_neg_eq_add] using isUnit_one_sub (-N) (locallyNilpotent_neg hN)

/-- Additive variant of `isUnit_unit_sub`: `L + N` is a unit whenever `L` is a unit commuting
with a locally nilpotent `N`. -/
theorem isUnit_unit_add (L : (Module.End R M)ˣ) (N : Module.End R M)
    (h : Commute (L : Module.End R M) N)
    (hN : ∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) : IsUnit ((L : Module.End R M) + N) := by
  simpa only [sub_neg_eq_add] using isUnit_unit_sub L (-N) h.neg_right (locallyNilpotent_neg hN)

/-- Symmetric invertibility transfer for commuting endomorphisms with locally nilpotent
difference (F l.3161–3176). -/
theorem isUnit_iff_of_commute_sub_locallyNilpotent {A B : Module.End R M}
    (hcomm : Commute A B) (hN : ∀ x : M, ∃ n : ℕ, ((A - B) ^ n) x = 0) :
    IsUnit A ↔ IsUnit B := by
  constructor
  · intro hA
    have hc : Commute (hA.unit : Module.End R M) (A - B) := by
      rw [IsUnit.unit_spec]
      exact (Commute.refl A).sub_right hcomm
    simpa only [IsUnit.unit_spec, sub_sub_cancel] using isUnit_unit_sub hA.unit (A - B) hc hN
  · intro hB
    have hN' : ∀ x : M, ∃ n : ℕ, ((B - A) ^ n) x = 0 := by
      simpa only [neg_sub] using locallyNilpotent_neg hN
    have hc : Commute (hB.unit : Module.End R M) (B - A) := by
      rw [IsUnit.unit_spec]
      exact (Commute.refl B).sub_right hcomm.symm
    simpa only [IsUnit.unit_spec, sub_sub_cancel] using isUnit_unit_sub hB.unit (B - A) hc hN'

/-- Characterization of membership in `nilScalarIdeal R M` directly in terms of scalar powers. -/
theorem mem_nilScalarIdeal_iff (a : R) :
    a ∈ nilScalarIdeal R M ↔ ∀ x : M, ∃ n : ℕ, a ^ n • x = 0 := by
  refine forall_congr' fun x => exists_congr fun n => ?_
  rw [← map_pow, Module.algebraMap_end_apply]

/-- Two scalars whose difference lies in `nilScalarIdeal R M` are simultaneously units or
non-units in `Module.End R M` (F l.3161–3176). -/
theorem isUnit_algebraMap_iff_of_sub_mem_nilScalarIdeal {a b : R}
    (h : a - b ∈ nilScalarIdeal R M) :
    IsUnit (algebraMap R (Module.End R M) a) ↔ IsUnit (algebraMap R (Module.End R M) b) := by
  refine isUnit_iff_of_commute_sub_locallyNilpotent
    ((Commute.all a b).map (algebraMap R (Module.End R M))) ?_
  intro x
  obtain ⟨n, hn⟩ := h x
  exact ⟨n, by simpa only [map_sub] using hn⟩

/-- Symmetric left/right localized-module equivalence (F l.3155–3179): if the two commuting
monoid actions `left, right : D →* R` have locally nilpotent differences on `M`, then a map
`f : M →ₗ[R] N` is a localization at `S.map left` if and only if it is a localization at
`S.map right`. -/
theorem isLocalizedModule_left_iff_right {N D : Type*} [AddCommGroup N] [Module R N] [Monoid D]
    (S : Submonoid D) (left right : D →* R) (f : M →ₗ[R] N)
    (h : ∀ d ∈ S, ∀ x : M, ∃ n : ℕ, (left d - right d) ^ n • x = 0) :
    IsLocalizedModule (S.map left) f ↔ IsLocalizedModule (S.map right) f := by
  constructor
  · intro _
    exact isLocalizedModule_right_of_left S left right f h
  · intro _
    refine isLocalizedModule_right_of_left S right left f fun d hd x => ?_
    obtain ⟨n, hn⟩ := h d hd x
    refine ⟨n, ?_⟩
    rw [← neg_sub (left d) (right d), neg_pow, mul_smul, hn, smul_zero]

/-- Canonical `R`-linear equivalence between the left-localized and right-localized modules
`LocalizedModule (S.map left) M ≃ₗ[R] LocalizedModule (S.map right) M` (F l.3155–3179). -/
def localizedModuleEquivOfLocallyNilpotent {D : Type*} [Monoid D]
    (S : Submonoid D) (left right : D →* R)
    (h : ∀ d ∈ S, ∀ x : M, ∃ n : ℕ, (left d - right d) ^ n • x = 0) :
    LocalizedModule (S.map left) M ≃ₗ[R] LocalizedModule (S.map right) M := by
  haveI : IsLocalizedModule (S.map right) (LocalizedModule.mkLinearMap (S.map left) M) :=
    isLocalizedModule_right_of_left S left right (LocalizedModule.mkLinearMap (S.map left) M) h
  exact (IsLocalizedModule.iso (S.map right) (LocalizedModule.mkLinearMap (S.map left) M)).symm

/-- `localizedModuleEquivOfLocallyNilpotent` intertwines the canonical localization maps from
`M`. -/
theorem localizedModuleEquivOfLocallyNilpotent_mkLinearMap {D : Type*} [Monoid D]
    (S : Submonoid D) (left right : D →* R)
    (h : ∀ d ∈ S, ∀ x : M, ∃ n : ℕ, (left d - right d) ^ n • x = 0) (x : M) :
    localizedModuleEquivOfLocallyNilpotent S left right h
        (LocalizedModule.mkLinearMap (S.map left) M x) =
      LocalizedModule.mkLinearMap (S.map right) M x := by
  have : IsLocalizedModule (S.map right) (LocalizedModule.mkLinearMap (S.map left) M) :=
    isLocalizedModule_right_of_left S left right (LocalizedModule.mkLinearMap (S.map left) M) h
  exact IsLocalizedModule.iso_symm_apply (S.map right)
    (LocalizedModule.mkLinearMap (S.map left) M) x

/-- The inverse of `localizedModuleEquivOfLocallyNilpotent` also intertwines the canonical
localization maps from `M`. -/
theorem localizedModuleEquivOfLocallyNilpotent_symm_mkLinearMap {D : Type*} [Monoid D]
    (S : Submonoid D) (left right : D →* R)
    (h : ∀ d ∈ S, ∀ x : M, ∃ n : ℕ, (left d - right d) ^ n • x = 0) (x : M) :
    (localizedModuleEquivOfLocallyNilpotent S left right h).symm
        (LocalizedModule.mkLinearMap (S.map right) M x) =
      LocalizedModule.mkLinearMap (S.map left) M x := by
  apply (localizedModuleEquivOfLocallyNilpotent S left right h).injective
  rw [LinearEquiv.apply_symm_apply, localizedModuleEquivOfLocallyNilpotent_mkLinearMap]

end EndomorphismGeomSeries

/-! ### `CommutingEndLocalizationPackage` -/

/-- Unified package for commuting end actions in a common commutative coefficient algebra `R`
acting on an `R`-module `M`, assembling `Localization`, `FractionActions`, and
`PolynomialComparison` (Paper F §§4.4, 5.3, l.2475–2479, 3155–3179). -/
structure CommutingEndLocalizationPackage (R M ι : Type*)
    [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Left/source end insertion scalars. -/
  left : ι → R
  /-- Right/target end insertion scalars. -/
  right : ι → R
  /-- Every generator difference acts locally nilpotently on `M`. -/
  genDiffNil : ∀ i : ι, left i - right i ∈ nilScalarIdeal R M
  /-- Multiplicative set of multivariate polynomial denominators. -/
  denoms : Submonoid (MvPolynomial ι R)

namespace CommutingEndLocalizationPackage

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (P : CommutingEndLocalizationPackage R M ι)

/-- Evaluation homomorphism for the left end action. -/
def evalLeft : MvPolynomial ι R →+* R := MvPolynomial.eval P.left

/-- Evaluation homomorphism for the right end action. -/
def evalRight : MvPolynomial ι R →+* R := MvPolynomial.eval P.right

/-- Left end action as an endomorphism of `M`. -/
def actLeft (p : MvPolynomial ι R) : Module.End R M :=
  algebraMap R (Module.End R M) (P.evalLeft p)

/-- Right end action as an endomorphism of `M`. -/
def actRight (p : MvPolynomial ι R) : Module.End R M :=
  algebraMap R (Module.End R M) (P.evalRight p)

/-- Every multivariate polynomial difference lies in `nilScalarIdeal R M`
(via `polynomial_difference_locallyNilpotent`, F l.3169–3172). -/
theorem poly_diff_mem_nilScalarIdeal (p : MvPolynomial ι R) :
    P.evalLeft p - P.evalRight p ∈ nilScalarIdeal R M :=
  polynomial_difference_locallyNilpotent R M P.left P.right P.genDiffNil p

/-- Every multivariate polynomial difference acts locally nilpotently on `M`. -/
theorem poly_diff_locallyNilpotent (p : MvPolynomial ι R) :
    ∀ x : M, ∃ n : ℕ, ((P.actLeft p - P.actRight p) ^ n) x = 0 := by
  intro x
  obtain ⟨n, hn⟩ := P.poly_diff_mem_nilScalarIdeal p x
  exact ⟨n, by simpa only [actLeft, actRight, ← map_sub] using hn⟩

/-- `1 - (actLeft p - actRight p)` is a unit in `Module.End R M` via `isUnit_one_sub`
(F l.3173–3176). -/
theorem isUnit_one_sub_poly_diff (p : MvPolynomial ι R) :
    IsUnit (1 - (P.actLeft p - P.actRight p)) :=
  isUnit_one_sub (P.actLeft p - P.actRight p) (P.poly_diff_locallyNilpotent p)

/-- Left and right polynomial actions are simultaneously invertible in `Module.End R M`
(via `isUnit_unit_sub`, F l.3164–3176). -/
theorem isUnit_act_iff (p : MvPolynomial ι R) :
    IsUnit (P.actLeft p) ↔ IsUnit (P.actRight p) :=
  isUnit_algebraMap_iff_of_sub_mem_nilScalarIdeal (P.poly_diff_mem_nilScalarIdeal p)

/-- Explicit finite geometric-series inverse for `actRight p` in terms of `actLeft p`
(F l.3173–3176). -/
theorem actRight_inv_eq_geom_sum (p : MvPolynomial ι R)
    (u v : (Module.End R M)ˣ)
    (hu : (u : Module.End R M) = P.actLeft p)
    (hv : (v : Module.End R M) = P.actRight p)
    {n : ℕ} {x : M}
    (hn : ((P.actLeft p - P.actRight p) ^ n) x = 0) :
    (↑v⁻¹ : Module.End R M) x =
      (∑ i ∈ Finset.range n,
        ((↑u⁻¹ : Module.End R M) * (P.actLeft p - P.actRight p)) ^ i)
        ((↑u⁻¹ : Module.End R M) x) := by
  have hcomm : Commute (u : Module.End R M) (P.actLeft p - P.actRight p) := by
    rw [hu]
    exact (Commute.refl _).sub_right
      ((Commute.all (P.evalLeft p) (P.evalRight p)).map (algebraMap R (Module.End R M)))
  have hv' : (v : Module.End R M) = (u : Module.End R M) - (P.actLeft p - P.actRight p) := by
    rw [hu, hv, sub_sub_cancel]
  exact isUnit_unit_sub_inv_apply u v (P.actLeft p - P.actRight p) hcomm hv' hn

/-- A linear map `f : M →ₗ[R] N` is a localization at `P.denoms.map P.evalLeft` if and only if
it is a localization at `P.denoms.map P.evalRight` (via `isLocalizedModule_right_of_left`,
F l.3155–3179). -/
theorem isLocalizedModule_iff {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    IsLocalizedModule (P.denoms.map P.evalLeft.toMonoidHom) f ↔
      IsLocalizedModule (P.denoms.map P.evalRight.toMonoidHom) f :=
  isLocalizedModule_left_iff_right P.denoms P.evalLeft.toMonoidHom P.evalRight.toMonoidHom f
    fun d _ => (mem_nilScalarIdeal_iff (P.evalLeft d - P.evalRight d)).mp
      (P.poly_diff_mem_nilScalarIdeal d)

/-- Canonical `R`-linear equivalence between the left-localized and right-localized modules
`M[S(L)⁻¹] ≃ₗ[R] M[S(U)⁻¹]` (F l.3155–3179). -/
def localizedEquiv :
    LocalizedModule (P.denoms.map P.evalLeft.toMonoidHom) M ≃ₗ[R]
      LocalizedModule (P.denoms.map P.evalRight.toMonoidHom) M :=
  localizedModuleEquivOfLocallyNilpotent P.denoms P.evalLeft.toMonoidHom P.evalRight.toMonoidHom
    fun d _ => (mem_nilScalarIdeal_iff (P.evalLeft d - P.evalRight d)).mp
      (P.poly_diff_mem_nilScalarIdeal d)

/-- `P.localizedEquiv` intertwines the canonical localization maps from `M`. -/
theorem localizedEquiv_mkLinearMap (x : M) :
    P.localizedEquiv (LocalizedModule.mkLinearMap (P.denoms.map P.evalLeft.toMonoidHom) M x) =
      LocalizedModule.mkLinearMap (P.denoms.map P.evalRight.toMonoidHom) M x :=
  localizedModuleEquivOfLocallyNilpotent_mkLinearMap P.denoms P.evalLeft.toMonoidHom
    P.evalRight.toMonoidHom
    (fun d _ => (mem_nilScalarIdeal_iff (P.evalLeft d - P.evalRight d)).mp
      (P.poly_diff_mem_nilScalarIdeal d)) x

/-- Transitivity of `CommutingEndLocalizationPackage`: chaining two compatible end comparisons
`L ⇝ U ⇝ W` with the same denominator set yields a direct comparison `L ⇝ W` whose localized
equivalence agrees on every image of `M` with the composite equivalence. -/
def trans (Q : CommutingEndLocalizationPackage R M ι)
    (hmid : P.right = Q.left) :
    CommutingEndLocalizationPackage R M ι where
  left := P.left
  right := Q.right
  genDiffNil i := by
    have hsplit : P.left i - Q.right i = (P.left i - P.right i) + (Q.left i - Q.right i) := by
      rw [← hmid]; ring
    rw [hsplit]
    exact (nilScalarIdeal R M).add_mem (P.genDiffNil i) (Q.genDiffNil i)
  denoms := P.denoms

/-- On every generator `mkLinearMap x`, `(P.trans Q hmid).localizedEquiv` coincides with
`Q.localizedEquiv ∘ P.localizedEquiv` whenever `P.denoms = Q.denoms`. -/
theorem trans_localizedEquiv_mkLinearMap (Q : CommutingEndLocalizationPackage R M ι)
    (hmid : P.right = Q.left) (x : M) :
    (P.trans Q hmid).localizedEquiv
        (LocalizedModule.mkLinearMap (P.denoms.map P.evalLeft.toMonoidHom) M x) =
      LocalizedModule.mkLinearMap (P.denoms.map Q.evalRight.toMonoidHom) M x :=
  (P.trans Q hmid).localizedEquiv_mkLinearMap x

end CommutingEndLocalizationPackage

end CommutingEndLocalization

/-! ## Section 3: Filtered bar endomorphisms and cap-compression localization -/

section FilteredBarCapCompression

variable {k : Type} [CommRing k] {C : DGCat k} {M : C.RightModule} {L : C.LeftModule}

/-! ### Algebra of `FilteredBarEnd` and monotonicity of `barCohomologyFiltration` -/

/-- The bar-length cohomology filtration `(barCohomologyFiltration M L).piece n` is monotone in
`n` (F l.3065–3072). -/
theorem barCohomologyFiltration_mono (M : C.RightModule) (L : C.LeftModule) :
    Monotone (barCohomologyFiltration M L).piece := by
  intro m n hmn ξ hξ
  rw [barCohomologyFiltration_piece_eq] at hξ ⊢
  obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
  exact ⟨⟨x, hz⟩, DGCat.barLength_mono M L hmn hx, rfl⟩

/-- The identity filtered bar endomorphism. -/
def filteredBarEndId (M : C.RightModule) (L : C.LeftModule) : FilteredBarEnd M L where
  toFun := LinearMap.id
  comm _ := rfl
  preservesLength _ _ hx := hx

/-- Composition of two filtered bar endomorphisms. -/
def filteredBarEndComp (Φ₁ Φ₂ : FilteredBarEnd M L) : FilteredBarEnd M L where
  toFun := Φ₁.toFun.comp Φ₂.toFun
  comm x := by
    simp only [LinearMap.comp_apply, Φ₂.comm, Φ₁.comm]
  preservesLength n x hx := Φ₁.preservesLength n _ (Φ₂.preservesLength n x hx)

/-- Sum of two filtered bar endomorphisms. -/
def filteredBarEndAdd (Φ₁ Φ₂ : FilteredBarEnd M L) : FilteredBarEnd M L where
  toFun := Φ₁.toFun + Φ₂.toFun
  comm x := by
    simp only [LinearMap.add_apply, map_add, Φ₁.comm, Φ₂.comm]
  preservesLength n x hx := add_mem (Φ₁.preservesLength n x hx) (Φ₂.preservesLength n x hx)

/-- Scalar multiple of a filtered bar endomorphism. -/
def filteredBarEndSmul (r : k) (Φ : FilteredBarEnd M L) : FilteredBarEnd M L where
  toFun := r • Φ.toFun
  comm x := by
    simp only [LinearMap.smul_apply, map_smul, Φ.comm]
  preservesLength n x hx := Submodule.smul_mem _ r (Φ.preservesLength n x hx)

/-- `filteredBarEndId` induces the identity on total bar cohomology. -/
theorem filteredBarEndId_mapH : (filteredBarEndId M L).mapH = 1 := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rfl

/-- `filteredBarEndComp` induces composition (multiplication in `Module.End`) on total bar
cohomology. -/
theorem filteredBarEndComp_mapH (Φ₁ Φ₂ : FilteredBarEnd M L) :
    (filteredBarEndComp Φ₁ Φ₂).mapH = Φ₁.mapH * Φ₂.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rfl

/-- `filteredBarEndComp` induces composition on each associated-graded cohomology
`H*(F_n / F_{n-1})`. -/
theorem filteredBarEndComp_associatedGradedMapH (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ) :
    (filteredBarEndComp Φ₁ Φ₂).associatedGradedMapH n =
      Φ₁.associatedGradedMapH n * Φ₂.associatedGradedMapH n := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  refine GComplex.cls_congr _ _ _ ?_
  induction x using Submodule.Quotient.induction_on with
  | H y => rfl

/-- `filteredBarEndAdd` induces addition on total bar cohomology. -/
theorem filteredBarEndAdd_mapH (Φ₁ Φ₂ : FilteredBarEnd M L) :
    (filteredBarEndAdd Φ₁ Φ₂).mapH = Φ₁.mapH + Φ₂.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  exact (Submodule.mkQ
    ((DGCat.barTensor M L).coboundaries.comap (DGCat.barTensor M L).cocycles.subtype)).map_add
    ⟨Φ₁.toFun x, GComplex.map_closed_of_comm Φ₁.toFun Φ₁.comm hx⟩
    ⟨Φ₂.toFun x, GComplex.map_closed_of_comm Φ₂.toFun Φ₂.comm hx⟩

/-- `filteredBarEndAdd` induces addition on each associated-graded cohomology
`H*(F_n / F_{n-1})`. -/
theorem filteredBarEndAdd_associatedGradedMapH (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ) :
    (filteredBarEndAdd Φ₁ Φ₂).associatedGradedMapH n =
      Φ₁.associatedGradedMapH n + Φ₂.associatedGradedMapH n := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  have hadd : (filteredBarEndAdd Φ₁ Φ₂).onAssociatedGraded n x =
      Φ₁.onAssociatedGraded n x + Φ₂.onAssociatedGraded n x := by
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      exact (barSubcomplexBelow M L n).carrier.mkQ.map_add
        (Φ₁.onSubcomplex n y) (Φ₂.onSubcomplex n y)
  exact (GComplex.cls_congr _ _ _ hadd).trans
    ((Submodule.mkQ ((barAssociatedGraded M L n).coboundaries.comap
        (barAssociatedGraded M L n).cocycles.subtype)).map_add
      ⟨Φ₁.onAssociatedGraded n x,
        GComplex.map_closed_of_comm _ (Φ₁.onAssociatedGraded_comm n) hx⟩
      ⟨Φ₂.onAssociatedGraded n x,
        GComplex.map_closed_of_comm _ (Φ₂.onAssociatedGraded_comm n) hx⟩)

/-- Unified cap-compression package for a pair of pairwise-commuting filtered bar-endomorphism
families on `DGCat.barTensor M L` agreeing on associated-graded cohomology `H*(F_n / F_{n-1})`
(Paper F §§5.2–5.3, l.3061–3079, 3161–3176). -/
structure FilteredBarCapCompressionPackage (M : C.RightModule) (L : C.LeftModule) (ι : Type*) where
  /-- Left/source insertion family on the two-sided bar complex. -/
  leftEnd : ι → FilteredBarEnd M L
  /-- Right/target insertion family on the two-sided bar complex. -/
  rightEnd : ι → FilteredBarEnd M L
  /-- Pairwise commutation of all insertion endomorphisms on `H*(barTensor M L)`. -/
  hcomm : PairwiseCommuting leftEnd rightEnd
  /-- Agreement of each insertion pair on every associated-graded cohomology `H*(F_n / F_{n-1})`. -/
  hgr : ∀ i n, (leftEnd i).associatedGradedMapH n = (rightEnd i).associatedGradedMapH n
  /-- Multiplicative set of multivariate pin denominators. -/
  denoms : Submonoid (MvPolynomial ι k)

namespace FilteredBarCapCompressionPackage

variable {ι : Type*}

/-- Construct a `FilteredBarCapCompressionPackage` from chain nullhomotopies on each associated
graded complex `F_n / F_{n-1}` (via `associatedGradedMapH_eq_of_nullHomotopy`, F l.3065–3072). -/
def ofNullHomotopy (leftEnd rightEnd : ι → FilteredBarEnd M L)
    (hcomm : PairwiseCommuting leftEnd rightEnd)
    (h : ι → ∀ n, Module.End k (barAssociatedGraded M L n).V)
    (hh : ∀ i n x, (barAssociatedGraded M L n).d (h i n x) +
      h i n ((barAssociatedGraded M L n).d x) =
        ((leftEnd i).sub (rightEnd i)).onAssociatedGraded n x)
    (denoms : Submonoid (MvPolynomial ι k)) :
    FilteredBarCapCompressionPackage M L ι where
  leftEnd := leftEnd
  rightEnd := rightEnd
  hcomm := hcomm
  hgr i n := FilteredBarEnd.associatedGradedMapH_eq_of_nullHomotopy
    (leftEnd i) (rightEnd i) n (h i n) (hh i n)
  denoms := denoms

/-- Construct a `FilteredBarCapCompressionPackage` from chain nullhomotopies directly on each
internal-differential bar layer `DGCat.barLayer M L n`
(via `associatedGradedMapH_eq_of_layer_nullHomotopy`, F l.3065–3072). -/
def ofLayerNullHomotopy (leftEnd rightEnd : ι → FilteredBarEnd M L)
    (hcomm : PairwiseCommuting leftEnd rightEnd)
    (h : ι → ∀ n, Module.End k (DGCat.barLayer M L n).V)
    (hh : ∀ i n x, (DGCat.barLayer M L n).d (h i n x) +
      h i n ((DGCat.barLayer M L n).d x) =
        DGCat.barTopLinear M L (leftEnd i).toFun n x -
          DGCat.barTopLinear M L (rightEnd i).toFun n x)
    (denoms : Submonoid (MvPolynomial ι k)) :
    FilteredBarCapCompressionPackage M L ι where
  leftEnd := leftEnd
  rightEnd := rightEnd
  hcomm := hcomm
  hgr i n := FilteredBarEnd.associatedGradedMapH_eq_of_layer_nullHomotopy
    (leftEnd i) (rightEnd i) n (h i n) (hh i n)
  denoms := denoms

variable (P : FilteredBarCapCompressionPackage M L ι)

/-- The commutative insertion algebra generated by `P.leftEnd` and `P.rightEnd` on `H*(Bar)`. -/
abbrev Alg := InsertionAlg P.leftEnd P.rightEnd P.hcomm

/-- The strictly lower bar-length subcomplex `F_{n-1} ⊆ F_n`. -/
def subcomplexBelow (_ : FilteredBarCapCompressionPackage M L ι) (n : ℕ) :
    GComplex.Subcomplex (DGCat.barSubcomplex M L n).complex :=
  barSubcomplexBelow M L n

/-- The `n`-th associated graded complex `F_n / F_{n-1}`. -/
def associatedGraded (_ : FilteredBarCapCompressionPackage M L ι) (n : ℕ) : GComplex k :=
  barAssociatedGraded M L n

/-- Canonical chain-level identification `F_n / F_{n-1} ≃ₗ[k] barLayer M L n` (F l.3061–3072). -/
def associatedGradedEquiv (P : FilteredBarCapCompressionPackage M L ι) (n : ℕ) :
    (P.associatedGraded n).V ≃ₗ[k] (DGCat.barLayer M L n).V :=
  barAssociatedGradedEquiv M L n

/-- Canonical cohomological identification `H*(F_n / F_{n-1}) ≃ₗ[k] H*(barLayer M L n)`
(F l.3061–3072). -/
def associatedGradedCohomologyEquiv (P : FilteredBarCapCompressionPackage M L ι) (n : ℕ) :
    (P.associatedGraded n).H ≃ₗ[k] (DGCat.barLayer M L n).H :=
  barAssociatedGradedCohomologyEquiv M L n

/-- Exhaustive bar-length filtration on total bar cohomology `H*(barTensor M L)` packaged as a
`Width.LengthFiltration` (F l.3065–3079). -/
def filtration (_ : FilteredBarCapCompressionPackage M L ι) :
    LengthFiltration (R := k) (DGCat.barTensor M L).H :=
  barCohomologyFiltration M L

/-- Exhaustivity of the bar subcomplex filtration (`⨆ n, F_n = ⊤`). -/
theorem subcomplex_exhaustive (_ : FilteredBarCapCompressionPackage M L ι) :
    (⨆ n : ℕ, (DGCat.barSubcomplex M L n).carrier) = ⊤ :=
  barSubcomplex_iSup_eq_top M L

/-- Each generator difference agrees on `barLayer M L n` first-page cohomology. -/
theorem gen_barPageOneMap_eq (i : ι) (n : ℕ) :
    DGCat.barPageOneMap M L (P.leftEnd i).toFun (P.leftEnd i).preservesLength
        (P.leftEnd i).comm n =
      DGCat.barPageOneMap M L (P.rightEnd i).toFun (P.rightEnd i).preservesLength
        (P.rightEnd i).comm n :=
  (FilteredBarEnd.associatedGradedMapH_eq_iff_barPageOneMap
    (P.leftEnd i) (P.rightEnd i) n).mp (P.hgr i n)

/-- Each generator difference kills piece `0` of `P.filtration` (F l.3065–3079). -/
theorem gen_diff_kills_piece_zero (i : ι) {ξ : (DGCat.barTensor M L).H}
    (hξ : ξ ∈ P.filtration.piece 0) :
    ((P.leftEnd i).mapH - (P.rightEnd i).mapH) ξ = 0 :=
  FilteredBarEnd.mapH_sub_kills_piece_zero (P.leftEnd i) (P.rightEnd i) (P.hgr i 0) hξ

/-- Each generator difference strictly lowers `P.filtration` from level `n + 1` to level `n`
(F l.3065–3079). -/
theorem gen_diff_lowers_piece (i : ι) (n : ℕ) {ξ : (DGCat.barTensor M L).H}
    (hξ : ξ ∈ P.filtration.piece (n + 1)) :
    ((P.leftEnd i).mapH - (P.rightEnd i).mapH) ξ ∈ P.filtration.piece n :=
  FilteredBarEnd.mapH_sub_lowers_piece (P.leftEnd i) (P.rightEnd i) n (P.hgr i (n + 1)) hξ

/-- Every cohomology class at filtration stage `n` is killed by the `(n + 1)`-st power of each
generator difference (F l.3069–3079). -/
theorem gen_diff_pow_kills (i : ι) (n : ℕ) {ξ : (DGCat.barTensor M L).H}
    (hξ : ξ ∈ P.filtration.piece n) :
    (((P.leftEnd i).mapH - (P.rightEnd i).mapH) ^ (n + 1)) ξ = 0 :=
  FilteredBarEnd.mapH_sub_pow_kills (P.leftEnd i) (P.rightEnd i) (P.hgr i) n hξ

/-- Every multivariate polynomial difference acts locally nilpotently on `H*(barTensor M L)`
(F l.3075–3079, 3165–3172). -/
theorem poly_diff_locallyNilpotent (p : MvPolynomial ι k) :
    ∀ ξ : (DGCat.barTensor M L).H,
      ∃ N : ℕ, ((evalBarEndLeft P.hcomm p - evalBarEndRight P.hcomm p) ^ N) ξ = 0 :=
  evalBarEnd_sub_locallyNilpotent P.hcomm P.hgr p

/-- Left and right bar-end polynomial evaluations are simultaneously units in
`Module.End k (DGCat.barTensor M L).H` (via `isUnit_evalBarEndLeft_iff_right`, F l.3161–3176). -/
theorem isUnit_left_iff_right (p : MvPolynomial ι k) :
    IsUnit (evalBarEndLeft P.hcomm p) ↔ IsUnit (evalBarEndRight P.hcomm p) :=
  isUnit_evalBarEndLeft_iff_right P.hcomm P.hgr p

/-- Explicit finite geometric-series formula for the right-action inverse `v⁻¹` in terms of `u⁻¹`
and `evalBarEndLeft p - evalBarEndRight p` (via `evalBarEndRight_inv_eq_geom_sum`,
F l.3173–3176). -/
theorem right_inv_eq_geom_sum (p : MvPolynomial ι k)
    (u v : (Module.End k (DGCat.barTensor M L).H)ˣ)
    (hu : (u : Module.End k (DGCat.barTensor M L).H) = evalBarEndLeft P.hcomm p)
    (hv : (v : Module.End k (DGCat.barTensor M L).H) = evalBarEndRight P.hcomm p)
    (n : ℕ) (ξ : (DGCat.barTensor M L).H)
    (hn : ((((↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) *
      (evalBarEndLeft P.hcomm p - evalBarEndRight P.hcomm p)) ^ n) ξ) = 0) :
    (↑v⁻¹ : Module.End k (DGCat.barTensor M L).H) ξ =
      (∑ i ∈ Finset.range n,
        ((↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) *
          (evalBarEndLeft P.hcomm p - evalBarEndRight P.hcomm p)) ^ i)
        ((↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) ξ) :=
  evalBarEndRight_inv_eq_geom_sum P.hcomm p u v hu hv n ξ hn

/-- Symmetric finite geometric-series formula for the left-action inverse `u⁻¹` in terms of `v⁻¹`
and `evalBarEndRight p - evalBarEndLeft p` (F l.3173–3176). -/
theorem left_inv_eq_geom_sum (p : MvPolynomial ι k)
    (u v : (Module.End k (DGCat.barTensor M L).H)ˣ)
    (hu : (u : Module.End k (DGCat.barTensor M L).H) = evalBarEndLeft P.hcomm p)
    (hv : (v : Module.End k (DGCat.barTensor M L).H) = evalBarEndRight P.hcomm p)
    (n : ℕ) (ξ : (DGCat.barTensor M L).H)
    (hn : ((evalBarEndLeft P.hcomm p - evalBarEndRight P.hcomm p) ^ n) ξ = 0) :
    (↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) ξ =
      (∑ i ∈ Finset.range n,
        ((↑v⁻¹ : Module.End k (DGCat.barTensor M L).H) *
          (evalBarEndRight P.hcomm p - evalBarEndLeft P.hcomm p)) ^ i)
        ((↑v⁻¹ : Module.End k (DGCat.barTensor M L).H) ξ) := by
  have hcomm : Commute (v : Module.End k (DGCat.barTensor M L).H)
      (evalBarEndRight P.hcomm p - evalBarEndLeft P.hcomm p) := by
    rw [hv]
    exact (Commute.refl _).sub_right (commute_evalBarEnd P.hcomm p p).symm
  have hu' : (u : Module.End k (DGCat.barTensor M L).H) =
      (v : Module.End k (DGCat.barTensor M L).H) -
        (evalBarEndRight P.hcomm p - evalBarEndLeft P.hcomm p) := by
    rw [hu, hv, sub_sub_cancel]
  have hn' : ((evalBarEndRight P.hcomm p - evalBarEndLeft P.hcomm p) ^ n) ξ = 0 := by
    rw [← neg_sub (evalBarEndLeft P.hcomm p), neg_pow, mul_apply_eq_comp, hn, map_zero]
  exact isUnit_unit_sub_inv_apply v u (evalBarEndRight P.hcomm p - evalBarEndLeft P.hcomm p)
    hcomm hu' hn'

/-- Localization-property equivalence on `H*(barTensor M L)` for any `P.Alg`-module `N`
(via `isLocalizedModule_evalBarEnd_iff`, F l.3161–3176). -/
theorem isLocalizedModule_iff {N : Type*} [AddCommGroup N] [Module P.Alg N]
    (f : (DGCat.barTensor M L).H →ₗ[P.Alg] N) :
    IsLocalizedModule (P.denoms.map (evalInsertionLeft P.hcomm).toMonoidHom) f ↔
      IsLocalizedModule (P.denoms.map (evalInsertionRight P.hcomm).toMonoidHom) f :=
  isLocalizedModule_evalBarEnd_iff P.hcomm P.hgr P.denoms f

/-- Canonical `P.Alg`-linear equivalence between left- and right-localized bar cohomology
(via `localizedBarCohomologyEquiv`, F l.3161–3176). -/
def localizedEquiv :
    LocalizedModule (P.denoms.map (evalInsertionLeft P.hcomm).toMonoidHom)
        (DGCat.barTensor M L).H ≃ₗ[P.Alg]
      LocalizedModule (P.denoms.map (evalInsertionRight P.hcomm).toMonoidHom)
        (DGCat.barTensor M L).H :=
  localizedBarCohomologyEquiv P.hcomm P.hgr P.denoms

/-- `P.localizedEquiv` intertwines the canonical localization maps from `H*(Bar)`
(via `localizedBarCohomologyEquiv_mkLinearMap`, F l.3161–3176). -/
theorem localizedEquiv_mkLinearMap (ξ : (DGCat.barTensor M L).H) :
    P.localizedEquiv
        (LocalizedModule.mkLinearMap
          (P.denoms.map (evalInsertionLeft P.hcomm).toMonoidHom) _ ξ) =
      LocalizedModule.mkLinearMap
        (P.denoms.map (evalInsertionRight P.hcomm).toMonoidHom) _ ξ :=
  localizedBarCohomologyEquiv_mkLinearMap P.hcomm P.hgr P.denoms ξ

/-- The inverse of `P.localizedEquiv` also intertwines the canonical localization maps. -/
theorem localizedEquiv_symm_mkLinearMap (ξ : (DGCat.barTensor M L).H) :
    P.localizedEquiv.symm
        (LocalizedModule.mkLinearMap
          (P.denoms.map (evalInsertionRight P.hcomm).toMonoidHom) _ ξ) =
      LocalizedModule.mkLinearMap
        (P.denoms.map (evalInsertionLeft P.hcomm).toMonoidHom) _ ξ := by
  apply P.localizedEquiv.injective
  rw [LinearEquiv.apply_symm_apply, P.localizedEquiv_mkLinearMap]

/-- **Structural bridge to Section 2 (`CommutingEndLocalizationPackage`):**
every `FilteredBarCapCompressionPackage` canonically instantiates a
`CommutingEndLocalizationPackage` over `R = P.Alg` acting on `H*(barTensor M L)`, lifting the
denominator submonoid along `MvPolynomial.map (algebraMap k P.Alg)` (F l.3075–3079, 3161–3176). -/
def toCommutingEndLocalizationPackage :
    CommutingEndLocalizationPackage P.Alg (DGCat.barTensor M L).H ι where
  left := insertionLeftGen P.hcomm
  right := insertionRightGen P.hcomm
  genDiffNil i ξ := by
    obtain ⟨N, hN⟩ := FilteredBarEnd.mapH_sub_locallyNilpotent (P.leftEnd i) (P.rightEnd i)
      (P.hgr i) ξ
    refine ⟨N, ?_⟩
    rw [← map_pow, Module.algebraMap_end_apply, InsertionAlg.pow_smul_eq]
    exact hN
  denoms := P.denoms.map (MvPolynomial.map (algebraMap k P.Alg)).toMonoidHom

/-- The bridged `CommutingEndLocalizationPackage` agrees on every `k`-polynomial `p` with
`evalBarEndLeft` and `evalBarEndRight` (via `InsertionAlg.smul_def`). -/
theorem toCommutingEndLocalizationPackage_act (p : MvPolynomial ι k)
    (ξ : (DGCat.barTensor M L).H) :
    P.toCommutingEndLocalizationPackage.actLeft
        (MvPolynomial.map (algebraMap k P.Alg) p) ξ =
      evalBarEndLeft P.hcomm p ξ ∧
    P.toCommutingEndLocalizationPackage.actRight
        (MvPolynomial.map (algebraMap k P.Alg) p) ξ =
      evalBarEndRight P.hcomm p ξ := by
  constructor
  · change (MvPolynomial.eval (insertionLeftGen P.hcomm)
      (MvPolynomial.map (algebraMap k P.Alg) p)) • ξ = _
    rw [MvPolynomial.eval_map]
    rfl
  · change (MvPolynomial.eval (insertionRightGen P.hcomm)
      (MvPolynomial.map (algebraMap k P.Alg) p)) • ξ = _
    rw [MvPolynomial.eval_map]
    rfl

end FilteredBarCapCompressionPackage

end FilteredBarCapCompression

/-! ## Section 4: Pole bounds, passage cones, width ideals, and paired regularization -/

section PoleBoundWidthRegularization

/-! ### Pole-series residue compatibility and width-ideal monotonicity -/

section PoleAndWidthBridges

variable {R : Type*} [CommRing R]

/-- The leading coefficient of `F.mul G` equals the `-(m + n)`-th Laurent coefficient of
`F.toLaurent * G.toLaurent` (F l.2817–2824). -/
theorem poleSeries_toLaurent_mul_neg_bound {m n : ℕ} (F : PoleSeries R m) (G : PoleSeries R n) :
    (F.toLaurent * G.toLaurent).coeff (-((m + n : ℕ) : ℤ)) = F.leading * G.leading := by
  rw [← PoleSeries.toLaurent_mul, PoleSeries.toLaurent_coeff, PoleSeries.coeff_neg_bound,
    PoleSeries.leading_mul]

/-- For a simple-pole series `F : PoleSeries R 1`, its Laurent residue (the `(-1)`-st coefficient)
is exactly its leading coefficient `F.leading` (F l.2814–2824, 3125–3138). -/
theorem poleSeries_one_residue (F : PoleSeries R 1) :
    F.toLaurent.coeff (-1) = F.leading := by
  simpa using (PoleSeries.toLaurent_coeff F (-1)).trans (PoleSeries.coeff_neg_bound F)

/-- Residue constancy test at a multi-center collision (F l.3125–3138): when exponents
`j : Fin k → ℤ` combine at a collision, the residue of `v^(∑ i, j i) p dv` is `p` if and only
if `∑ i, j i = -1` (and `0` otherwise). -/
theorem residue_constant_test_collision_sum {k : ℕ} (p : R) (j : Fin k → ℤ) :
    (HahnSeries.single (∑ i : Fin k, j i) p : LaurentSeries R).coeff (-1) =
      if ∑ i : Fin k, j i = -1 then p else 0 :=
  residue_constant_test R p (∑ i : Fin k, j i)

/-- Transporting a `PoleSeries` along a ring homomorphism `f : R →+* S` carries a unit modulo `I`
to a unit modulo `Ideal.map f I` (F l.2524–2543, 2817–2824). -/
theorem poleSeries_leading_map_unit_mod {S : Type*} [CommRing S] (f : R →+* S)
    (I : Ideal R) {m : ℕ} (F : PoleSeries R m)
    (hF : IsUnit (Ideal.Quotient.mk I F.leading)) :
    IsUnit (Ideal.Quotient.mk (Ideal.map f I) (F.map f).leading) := by
  let qmap : R ⧸ I →+* S ⧸ Ideal.map f I :=
    Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map
  have hunit := hF.map qmap
  simpa only [qmap, PoleSeries.leading_map, Ideal.quotientMap_mk] using hunit

/-- Monotone width-ideal invertibility: if `c` admits a candidate inverse `d` modulo
`widthIdeal factor m₁` and `m₁ ≤ m₂`, then `c` is a unit modulo `widthIdeal factor m₂` and acts
bijectively on every `R`-module annihilated by `widthIdeal factor m₂` (F l.2487–2491,
2805–2811). -/
theorem widthIdeal_bijective_of_inverse_mono (factor : ℕ → Set R) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (c d : R) (hinv : c * d - 1 ∈ widthIdeal factor m₁)
    {M : Type*} [AddCommGroup M] [Module R M]
    (hM : ∀ r ∈ widthIdeal factor m₂, ∀ x : M, r • x = 0) :
    IsUnit (Ideal.Quotient.mk (widthIdeal factor m₂) c) ∧
    Function.Bijective (fun x : M => c • x) := by
  have hinv₂ : c * d - 1 ∈ widthIdeal factor m₂ := widthIdeal_mono factor hm hinv
  have hu : IsUnit (Ideal.Quotient.mk (widthIdeal factor m₂) c) :=
    unit_mod_of_inverse (widthIdeal factor m₂) c d hinv₂
  exact ⟨hu, bijective_smul_of_unit_mod (widthIdeal factor m₂) c hu hM⟩

/-- On any `PUnit`-indexed single-cut configuration, `widthIdeal` equals `multiCutWidthIdeal`. -/
theorem widthIdeal_eq_multiCutWidthIdeal (factor : ℕ → Set R) (m : ℕ) :
    widthIdeal factor m =
      multiCutWidthIdeal (Cut := PUnit) (fun w => factor (w PUnit.unit)) (fun _ => 0)
        PUnit.unit m := by
  unfold widthIdeal multiCutWidthIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨n, hn, hx⟩
    exact ⟨fun _ => n, hn, fun c hc => (hc rfl).elim, hx⟩
  · rintro ⟨w, hw, _, hxw⟩
    exact ⟨w PUnit.unit, hw, hxw⟩

end PoleAndWidthBridges

/-! ### Adjacent passage-cone squares and multi-passage chains (`PassageCone`) -/

section PassageConeBridge

open CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- A homotopy-commutative square of cochain complexes representing two unresolved crossings at
adjacent sweep passages (Paper F Figure 3, l.2864–2873, 2896–2905). -/
structure AdjacentPassageSquare (C : Type*) [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] where
  /-- Upper-left mixed resolution `A`. -/
  A : CochainComplex C ℤ
  /-- Doubly selected smoothing `B`. -/
  B : CochainComplex C ℤ
  /-- Double crossing corner `D`. -/
  D : CochainComplex C ℤ
  /-- Lower-right mixed resolution `E`. -/
  E : CochainComplex C ℤ
  /-- Left vertical differential/saddle `A ⟶ D`. -/
  v : A ⟶ D
  /-- Right vertical differential/saddle `B ⟶ E`. -/
  w : B ⟶ E
  /-- Top horizontal differential/saddle `A ⟶ B`. -/
  a : A ⟶ B
  /-- Bottom horizontal differential/saddle `D ⟶ E`. -/
  b : D ⟶ E
  /-- Homotopy witnessing commutativity `v ≫ b ≃ a ≫ w`. -/
  homotopy : Homotopy (v ≫ b) (a ≫ w)

namespace AdjacentPassageSquare

variable (Sq : AdjacentPassageSquare C)

/-- The upper route across the adjacent passage square `mappingCone w ⟶ mappingCone (a⟦1⟧')`
(via `PassageCone.upper`, F l.2868–2873). -/
def upperMap : mappingCone Sq.w ⟶ mappingCone (Sq.a⟦(1 : ℤ)⟧') :=
  PassageCone.upper Sq.homotopy

/-- Factorization of `Sq.upperMap` through the shifted doubly selected smoothing `B⟦1⟧`
(via `PassageCone.upper_eq`, F l.2868–2873, 2896–2901). -/
theorem upperMap_eq :
    Sq.upperMap = (mappingCone.triangle Sq.w).mor₃ ≫ mappingCone.inr (Sq.a⟦(1 : ℤ)⟧') :=
  PassageCone.upper_eq Sq.homotopy

/-- Whenever both mixed resolutions `A` and `E` belong to a triangulated subcategory `P` of the
homotopy category, `Sq.upperMap` is inverted modulo `P` (via `PassageCone.upper_mem`,
F l.2870–2873, 2920–2927). -/
theorem upperMap_mem_trW [HasZeroObject C]
    (P : ObjectProperty (HomotopyCategory C (.up ℤ))) [P.IsTriangulated]
    (hA : P ((HomotopyCategory.quotient C (.up ℤ)).obj Sq.A))
    (hE : P ((HomotopyCategory.quotient C (.up ℤ)).obj Sq.E)) :
    P.trW ((HomotopyCategory.quotient C (.up ℤ)).map Sq.upperMap) :=
  PassageCone.upper_mem Sq.homotopy P hA hE

end AdjacentPassageSquare

/-- A chain of `n` morphisms each identified up to isomorphism with `AdjacentPassageSquare.upperMap`
whose mixed corners lie in a triangulated subcategory `P` is inverted modulo `P`
(bridging `AdjacentPassageSquare` and `passageCone_chain_mem_trW`, F l.2868–2927). -/
theorem adjacentPassageSquare_chain_mem_trW [HasZeroObject C]
    (P : ObjectProperty (HomotopyCategory C (.up ℤ))) [P.IsTriangulated]
    {n : ℕ} {X : Fin (n + 1) → CochainComplex C ℤ}
    (f : ∀ i : Fin n, X i.castSucc ⟶ X i.succ)
    (sq : Fin n → AdjacentPassageSquare C)
    (e₁ : ∀ i : Fin n, X i.castSucc ≅ mappingCone (sq i).w)
    (e₂ : ∀ i : Fin n, mappingCone ((sq i).a⟦(1 : ℤ)⟧') ≅ X i.succ)
    (hf : ∀ i : Fin n, f i = (e₁ i).hom ≫ (sq i).upperMap ≫ (e₂ i).hom)
    (hA : ∀ i : Fin n, P ((HomotopyCategory.quotient C (.up ℤ)).obj (sq i).A))
    (hE : ∀ i : Fin n, P ((HomotopyCategory.quotient C (.up ℤ)).obj (sq i).E)) :
    P.trW ((HomotopyCategory.quotient C (.up ℤ)).map (chainComp f)) :=
  passageCone_chain_mem_trW P f fun i =>
    ⟨(sq i).A, (sq i).B, (sq i).D, (sq i).E, (sq i).v, (sq i).w, (sq i).a, (sq i).b,
      (sq i).homotopy, e₁ i, e₂ i, hf i, hA i, hE i⟩

end PassageConeBridge

/-! ### `PoleBoundWidthRegularizationPackage` -/

/-- Unified package for Paper F §4.4 width-`m` balanced sweep regularization
(l.2805–2933), assembling `Pole`, `PassageCone`, `Width`, and `WidthRegularization`. -/
structure PoleBoundWidthRegularizationPackage (R : Type*) [CommRing R]
    (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C] where
  /-- Scalar evaluation on endomorphisms of the monoidal unit `𝟙_ C`. -/
  unitScalars : UnitScalars R C
  /-- Lower-width monoidal ideal of morphisms in `C`. -/
  monoidalIdeal : MonoidalIdeal C
  /-- Lower-width scalar ideal filtration in `R`. -/
  widthIdeals : ℕ → Ideal R
  /-- Active balanced width `m`. -/
  m : ℕ
  /-- Balance hypothesis `2 * (m / 2) = m`. -/
  hm : 2 * (m / 2) = m
  /-- Scalar evaluation sends lower-width endomorphisms of `𝟙_ C` into `widthIdeals (m - 2)`. -/
  hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, monoidalIdeal.mem e → unitScalars.eval e ∈ widthIdeals (m - 2)
  /-- Positive oriented sequence of `m / 2` simple-pole passages. -/
  posPass : Fin (m / 2) → PoleSeries R 1
  /-- Negative oriented sequence of `m / 2` simple-pole passages. -/
  negPass : Fin (m / 2) → PoleSeries R 1
  /-- Tensor-invertible object carrying the positive stacking trace. -/
  Bpos : C
  /-- Tensor-invertible object carrying the negative stacking trace. -/
  Bneg : C
  /-- Tensor-invertibility witness for `Bpos` modulo `monoidalIdeal`. -/
  Tpos : TensorInvertible monoidalIdeal Bpos
  /-- Tensor-invertibility witness for `Bneg` modulo `monoidalIdeal`. -/
  Tneg : TensorInvertible monoidalIdeal Bneg
  /-- Positive smoothing transition invertible modulo `monoidalIdeal`. -/
  fpos : ModIso monoidalIdeal Bpos Bpos
  /-- Negative smoothing transition invertible modulo `monoidalIdeal`. -/
  fneg : ModIso monoidalIdeal Bneg Bneg
  /-- Positive leading product agrees with the positive stacking trace modulo
  `widthIdeals (m - 2)`. -/
  hposCone : (∏ j : Fin (m / 2), (posPass j).leading) -
    unitScalars.eval (Tpos.stackTrace fpos.hom) ∈ widthIdeals (m - 2)
  /-- Negative leading product agrees with the negative stacking trace modulo
  `widthIdeals (m - 2)`. -/
  hnegCone : (∏ j : Fin (m / 2), (negPass j).leading) -
    unitScalars.eval (Tneg.stackTrace fneg.hom) ∈ widthIdeals (m - 2)

namespace PoleBoundWidthRegularizationPackage

variable {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
variable (W : PoleBoundWidthRegularizationPackage R C)

/-- Regularized positive oriented sweep of pole bound `m / 2`. -/
def posSweep : PoleSeries R (W.m / 2) := PoleSeries.finProd W.posPass

/-- Regularized negative oriented sweep of pole bound `m / 2`. -/
def negSweep : PoleSeries R (W.m / 2) := PoleSeries.finProd W.negPass

/-- Regularized paired balanced sweep of exact pole bound `m` (F l.2817–2827). -/
def pairedSweep : PoleSeries R W.m :=
  PoleSeries.pairedBalancedSweep W.hm W.posSweep W.negSweep

/-- All Laurent coefficients of `W.pairedSweep` strictly below `-m` vanish (F l.2817–2827). -/
theorem coeff_below_zero (j : ℤ) (hj : j < -(W.m : ℤ)) : W.pairedSweep.coeff j = 0 :=
  PoleSeries.coeff_pairedBalancedSweep_below W.hm W.posSweep W.negSweep j hj

/-- The paired sweep Laurent series equals the product of all positive and negative passage
Laurent series. -/
theorem toLaurent_paired_eq :
    W.pairedSweep.toLaurent =
      (∏ j : Fin (W.m / 2), (W.posPass j).toLaurent) *
      (∏ j : Fin (W.m / 2), (W.negPass j).toLaurent) := by
  unfold pairedSweep posSweep negSweep
  rw [PoleSeries.pairedBalancedSweep, PoleSeries.toLaurent_castOrder,
    PoleSeries.toLaurent_pairedSweep, PoleSeries.toLaurent_finProd, PoleSeries.toLaurent_finProd]

/-- The paired leading coefficient equals the product of all positive and negative passage
leading coefficients (F l.2817–2827). -/
theorem leading_paired_eq :
    W.pairedSweep.leading =
      (∏ j : Fin (W.m / 2), (W.posPass j).leading) *
      (∏ j : Fin (W.m / 2), (W.negPass j).leading) := by
  unfold pairedSweep posSweep negSweep
  rw [PoleSeries.leading_pairedBalancedSweep, PoleSeries.leading_finProd,
    PoleSeries.leading_finProd]

/-- The positive oriented leading coefficient is a unit modulo `W.widthIdeals (W.m - 2)`. -/
theorem pos_leading_isUnit_mod :
    IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.posSweep.leading) := by
  refine isUnit_mod_of_sub_mem (W.widthIdeals (W.m - 2))
    (W.Tpos.stackTrace_isUnit_mod W.unitScalars (W.widthIdeals (W.m - 2)) W.hJI W.fpos) ?_
  simpa only [posSweep, PoleSeries.leading_finProd] using W.hposCone

/-- The negative oriented leading coefficient is a unit modulo `W.widthIdeals (W.m - 2)`. -/
theorem neg_leading_isUnit_mod :
    IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.negSweep.leading) := by
  refine isUnit_mod_of_sub_mem (W.widthIdeals (W.m - 2))
    (W.Tneg.stackTrace_isUnit_mod W.unitScalars (W.widthIdeals (W.m - 2)) W.hJI W.fneg) ?_
  simpa only [negSweep, PoleSeries.leading_finProd] using W.hnegCone

/-- The paired balanced-sweep leading coefficient is a unit modulo `W.widthIdeals (W.m - 2)`
(via `PoleSeries.leading_mul_unit_mod` and `width_regularization_paired_unit`,
F l.2805–2827, 2920–2933). -/
theorem paired_leading_isUnit_mod :
    IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.pairedSweep.leading) :=
  pairedBalancedSweep_leading_isUnit_mod W.widthIdeals W.hm W.posSweep W.negSweep
    W.pos_leading_isUnit_mod W.neg_leading_isUnit_mod

/-- The tensor-stacked trace on `W.Bpos ⊗ W.Bneg` agrees with `W.pairedSweep.leading` modulo
`W.widthIdeals (W.m - 2)` (via `TensorInvertible.stackTrace_tensor`, F l.2828–2848, 2924–2933). -/
theorem paired_leading_sub_tensor_stackTrace_mem :
    W.pairedSweep.leading -
      W.unitScalars.eval ((W.Tpos.tensor W.Tneg).stackTrace (W.fpos.tensor W.fneg).hom) ∈
      W.widthIdeals (W.m - 2) := by
  rw [ModIso.tensor_hom,
    TensorInvertible.stackTrace_tensor W.unitScalars W.Tpos W.Tneg W.fpos.hom W.fneg.hom,
    W.leading_paired_eq]
  have hsplit : (∏ j : Fin (W.m / 2), (W.posPass j).leading) *
        (∏ j : Fin (W.m / 2), (W.negPass j).leading) -
      W.unitScalars.eval (W.Tpos.stackTrace W.fpos.hom) *
        W.unitScalars.eval (W.Tneg.stackTrace W.fneg.hom) =
      ((∏ j : Fin (W.m / 2), (W.posPass j).leading) -
        W.unitScalars.eval (W.Tpos.stackTrace W.fpos.hom)) *
          (∏ j : Fin (W.m / 2), (W.negPass j).leading) +
      W.unitScalars.eval (W.Tpos.stackTrace W.fpos.hom) *
        ((∏ j : Fin (W.m / 2), (W.negPass j).leading) -
          W.unitScalars.eval (W.Tneg.stackTrace W.fneg.hom)) := by ring
  rw [hsplit]
  exact (W.widthIdeals (W.m - 2)).add_mem
    ((W.widthIdeals (W.m - 2)).mul_mem_right _ W.hposCone)
    ((W.widthIdeals (W.m - 2)).mul_mem_left _ W.hnegCone)

/-- On any `R`-module annihilated by `W.widthIdeals (W.m - 2)`, the paired leading coefficient
acts bijectively (via `bijective_smul_of_unit_mod`, F l.2805–2811, 2920–2933). -/
theorem bijective_on_annihilated_module {M : Type*} [AddCommGroup M] [Module R M]
    (hM : ∀ r ∈ W.widthIdeals (W.m - 2), ∀ x : M, r • x = 0) :
    Function.Bijective (fun x : M => W.pairedSweep.leading • x) :=
  bijective_smul_of_unit_mod (W.widthIdeals (W.m - 2)) W.pairedSweep.leading
    W.paired_leading_isUnit_mod hM

/-- On any `R`-module where `W.widthIdeals (W.m - 2)` acts locally nilpotently, the paired
leading coefficient is a unit in `Module.End R M` and acts bijectively (F l.2920–2933). -/
theorem isUnit_and_bijective_on_nil_module {M : Type*} [AddCommGroup M] [Module R M]
    (hI : W.widthIdeals (W.m - 2) ≤ nilScalarIdeal R M) :
    IsUnit (algebraMap R (Module.End R M) W.pairedSweep.leading) ∧
    Function.Bijective (fun x : M => W.pairedSweep.leading • x) :=
  ⟨isUnit_end_of_unit_mod_of_nil (W.widthIdeals (W.m - 2)) W.pairedSweep.leading
      W.paired_leading_isUnit_mod hI,
   bijective_smul_of_unit_mod_of_nil (W.widthIdeals (W.m - 2)) W.pairedSweep.leading
      W.paired_leading_isUnit_mod hI⟩

/-- Subtracting any commuting locally nilpotent endomorphism preserves invertibility of the
paired leading coefficient (F l.2920–2933, 3161–3176). -/
theorem isUnit_sub_locallyNilpotent {M : Type*} [AddCommGroup M] [Module R M]
    (hI : W.widthIdeals (W.m - 2) ≤ nilScalarIdeal R M)
    (N : Module.End R M)
    (hcomm : Commute (algebraMap R (Module.End R M) W.pairedSweep.leading) N)
    (hN : ∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) :
    IsUnit (algebraMap R (Module.End R M) W.pairedSweep.leading - N) :=
  isUnit_pairedBalancedSweep_sub_locallyNilpotent W.widthIdeals W.hm W.posSweep W.negSweep
    W.pos_leading_isUnit_mod W.neg_leading_isUnit_mod hI N hcomm hN

/-- Subtracting any commuting endomorphism that strictly lowers an exhaustive `LengthFiltration`
preserves invertibility of the paired leading coefficient
(via `isUnit_pairedBalancedSweep_sub_filtrationLowering`, F l.2920–2933, 3069–3079). -/
theorem isUnit_sub_filtrationLowering {M : Type*} [AddCommGroup M] [Module R M]
    (hI : W.widthIdeals (W.m - 2) ≤ nilScalarIdeal R M)
    (F : LengthFiltration (R := R) M) (N : Module.End R M)
    (hcomm : Commute (algebraMap R (Module.End R M) W.pairedSweep.leading) N)
    (hzero : ∀ x ∈ F.piece 0, N x = 0)
    (hlower : ∀ n x, x ∈ F.piece (n + 1) → N x ∈ F.piece n) :
    IsUnit (algebraMap R (Module.End R M) W.pairedSweep.leading - N) :=
  isUnit_pairedBalancedSweep_sub_filtrationLowering W.widthIdeals W.hm W.posSweep W.negSweep
    W.pos_leading_isUnit_mod W.neg_leading_isUnit_mod hI F N hcomm hzero hlower

/-- Base-change stability: transporting the paired sweep along any ring homomorphism `f : R →+* S`
preserves the pole bound `W.m`, the leading product factorization, and invertibility modulo
`Ideal.map f (W.widthIdeals (W.m - 2))` (F l.2524–2543, 2817–2827). -/
theorem map_pairedSweep_regularization {S : Type*} [CommRing S] (f : R →+* S) :
    (∀ j : ℤ, j < -(W.m : ℤ) → (W.pairedSweep.map f).coeff j = 0) ∧
    (W.pairedSweep.map f).leading =
      (∏ j : Fin (W.m / 2), f (W.posPass j).leading) *
      (∏ j : Fin (W.m / 2), f (W.negPass j).leading) ∧
    IsUnit (Ideal.Quotient.mk (Ideal.map f (W.widthIdeals (W.m - 2)))
      (W.pairedSweep.map f).leading) := by
  refine ⟨fun j hj => (W.pairedSweep.map f).coeff_below j hj, ?_,
    poleSeries_leading_map_unit_mod f (W.widthIdeals (W.m - 2)) W.pairedSweep
      W.paired_leading_isUnit_mod⟩
  rw [PoleSeries.leading_map, W.leading_paired_eq, map_mul, map_prod, map_prod]

/-- Combined paired-unit summary given `W : PoleBoundWidthRegularizationPackage`, instantiated
from `width_regularization_paired_unit` (Paper F §4.4, F l.2805–2933). -/
theorem paired_unit_summary.{w} :
    (∀ j : ℤ, j < -(W.m : ℤ) → W.pairedSweep.coeff j = 0) ∧
    W.pairedSweep.leading =
      (∏ j : Fin (W.m / 2), (W.posPass j).leading) *
      (∏ j : Fin (W.m / 2), (W.negPass j).leading) ∧
    IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.posSweep.leading) ∧
    IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.negSweep.leading) ∧
    IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.pairedSweep.leading) ∧
    (∀ (M : Type w) [AddCommGroup M] [Module R M],
      (∀ r ∈ W.widthIdeals (W.m - 2), ∀ x : M, r • x = 0) →
      Function.Bijective (fun x : M => W.pairedSweep.leading • x) ∧
      ∀ (N : Module.End R M),
        Commute (algebraMap R (Module.End R M) W.pairedSweep.leading) N →
        (∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) →
        IsUnit (algebraMap R (Module.End R M) W.pairedSweep.leading - N)) :=
  width_regularization_paired_unit.{_, _, _, w} W.unitScalars W.monoidalIdeal W.widthIdeals
    W.hm W.hJI W.posPass W.negPass W.Tpos W.Tneg W.fpos W.fneg W.hposCone W.hnegCone

end PoleBoundWidthRegularizationPackage

end PoleBoundWidthRegularization

/-! ## Section 5: Combined theorems across all four packages -/

section MasterAssembly

universe u v

/-- **Bar-cohomology cap compression + width regularization + localization:**
Given a `FilteredBarCapCompressionPackage` `B` on `DGCat.barTensor M L` and a
`PoleBoundWidthRegularizationPackage` `W` over `B.Alg` whose lower-width ideal acts locally
nilpotently on `H*(barTensor M L)`:
1. The paired balanced-sweep leading coefficient `W.pairedSweep.leading` acts bijectively and as
   a unit on `H*(barTensor M L)`.
2. Perturbing `W.pairedSweep.leading` by any generator difference `(Φ₁ i).mapH - (Φ₂ i).mapH`
   (which strictly lowers the exhaustive bar-length filtration `B.filtration`) remains a unit in
   `Module.End k (DGCat.barTensor M L).H`.
3. Perturbing `W.pairedSweep.leading` by any multivariate polynomial difference
   `evalBarEndLeft p - evalBarEndRight p` remains a unit in `Module.End k (DGCat.barTensor M L).H`.
4. Left and right bar-end polynomial actions have identical invertibility and canonically
   isomorphic localized bar cohomology modules `B.localizedEquiv` intertwining `mkLinearMap`
   (Paper F §§4.4, 5.2–5.3, l.2805–2933, 3061–3079, 3161–3176). -/
theorem barCohomology_pairedSweep_regularization_and_localization
    {k : Type} [CommRing k] {C : DGCat k} {M : C.RightModule} {L : C.LeftModule} {ι : Type*}
    (B : FilteredBarCapCompressionPackage M L ι)
    {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    [Linear B.Alg D] [MonoidalLinear B.Alg D]
    (W : PoleBoundWidthRegularizationPackage B.Alg D)
    (hI : W.widthIdeals (W.m - 2) ≤ nilScalarIdeal B.Alg (DGCat.barTensor M L).H) :
    Function.Bijective (fun ξ : (DGCat.barTensor M L).H => W.pairedSweep.leading • ξ) ∧
    (∀ i : ι, IsUnit (InsertionAlg.toEndRingHom W.pairedSweep.leading -
      ((B.leftEnd i).mapH - (B.rightEnd i).mapH))) ∧
    (∀ p : MvPolynomial ι k,
      IsUnit (InsertionAlg.toEndRingHom W.pairedSweep.leading -
        (evalBarEndLeft B.hcomm p - evalBarEndRight B.hcomm p))) ∧
    (∀ p : MvPolynomial ι k,
      IsUnit (evalBarEndLeft B.hcomm p) ↔ IsUnit (evalBarEndRight B.hcomm p)) ∧
    (∀ ξ : (DGCat.barTensor M L).H,
      B.localizedEquiv
          (LocalizedModule.mkLinearMap
            (B.denoms.map (evalInsertionLeft B.hcomm).toMonoidHom) _ ξ) =
        LocalizedModule.mkLinearMap
          (B.denoms.map (evalInsertionRight B.hcomm).toMonoidHom) _ ξ) := by
  have hbij := (W.isUnit_and_bijective_on_nil_module hI).2
  have hunitK : IsUnit (InsertionAlg.toEndRingHom W.pairedSweep.leading) :=
    (Module.End.isUnit_iff _).mpr hbij
  refine ⟨hbij, ?_, ?_, fun p => B.isUnit_left_iff_right p,
    fun ξ => B.localizedEquiv_mkLinearMap ξ⟩
  · intro i
    have hcomm_i : Commute (InsertionAlg.toEndRingHom W.pairedSweep.leading)
        ((B.leftEnd i).mapH - (B.rightEnd i).mapH) := by
      have hL : (B.leftEnd i).mapH = InsertionAlg.toEndRingHom (insertionLeftGen B.hcomm i) := rfl
      have hR : (B.rightEnd i).mapH = InsertionAlg.toEndRingHom (insertionRightGen B.hcomm i) := rfl
      rw [hL, hR, ← map_sub]
      exact (Commute.all W.pairedSweep.leading
        (insertionLeftGen B.hcomm i - insertionRightGen B.hcomm i)).map InsertionAlg.toEndRingHom
    have hnil_i : ∀ ξ : (DGCat.barTensor M L).H,
        ∃ n : ℕ, (((B.leftEnd i).mapH - (B.rightEnd i).mapH) ^ n) ξ = 0 :=
      B.filtration.locallyNilpotent ((B.leftEnd i).mapH - (B.rightEnd i).mapH)
        (fun _ hξ => B.gen_diff_kills_piece_zero i hξ)
        (fun n _ hξ => B.gen_diff_lowers_piece i n hξ)
    simpa only [IsUnit.unit_spec] using
      isUnit_unit_sub hunitK.unit ((B.leftEnd i).mapH - (B.rightEnd i).mapH)
        (hunitK.unit_spec.symm ▸ hcomm_i) hnil_i
  · intro p
    have hcomm_p : Commute (InsertionAlg.toEndRingHom W.pairedSweep.leading)
        (evalBarEndLeft B.hcomm p - evalBarEndRight B.hcomm p) := by
      have hL : evalBarEndLeft B.hcomm p =
          InsertionAlg.toEndRingHom (evalInsertionLeft B.hcomm p) := rfl
      have hR : evalBarEndRight B.hcomm p =
          InsertionAlg.toEndRingHom (evalInsertionRight B.hcomm p) := rfl
      rw [hL, hR, ← map_sub]
      exact (Commute.all W.pairedSweep.leading
        (evalInsertionLeft B.hcomm p - evalInsertionRight B.hcomm p)).map InsertionAlg.toEndRingHom
    simpa only [IsUnit.unit_spec] using
      isUnit_unit_sub hunitK.unit (evalBarEndLeft B.hcomm p - evalBarEndRight B.hcomm p)
        (hunitK.unit_spec.symm ▸ hcomm_p) (B.poly_diff_locallyNilpotent p)

/-- **Collision completion + coprime Laurent splitting + pole regularization:**
Given a `CollisionFiltrationCompletionPackage` `K` for a monic divisor `K.p : S[X]`, a coprime
factor `q : S[X]`, and a `PoleBoundWidthRegularizationPackage` `W` over `S[X]`:
1. `K.η` is an isomorphism at every finite order `K.p ^ n`, commuting with all truncation
   recoveries `m ≤ n`.
2. `OrderedCompletion K.p` is `K.p`-adically complete and embeds injectively into
   `OrderedLaurent K.p`, while `K.p * q` splits both completion and Laurent localization
   bijectively into products.
3. Transporting `W.pairedSweep` to `OrderedCompletion K.p` (and further to `OrderedLaurent K.p`)
   preserves the pole bound `W.m`, preserves the leading product formula, and keeps the leading
   coefficient a unit modulo the pushed-forward lower-width ideal
   (Paper F §§3.5–3.6, 4.4, l.2122–2171, 2524–2546, 2805–2933). -/
theorem collision_completion_and_pole_regularization
    {S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [IsTriangulated D]
    (K : CollisionFiltrationCompletionPackage S D)
    {q : S[X]} (hcop : IsCoprime K.p q)
    {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Linear S[X] C] [MonoidalLinear S[X] C]
    (W : PoleBoundWidthRegularizationPackage S[X] C) :
    (∀ n : ℕ, IsIso (K.η.app (collisionFibre (K.p ^ n)))) ∧
    (∀ {m n : ℕ} (h : m ≤ n),
      K.G.map (K.truncMor h) ≫ (K.levelIso m).inv =
        (K.levelIso n).inv ≫ K.F.map (K.truncMor h)) ∧
    IsAdicComplete (Ideal.span {K.p}) (OrderedCompletion K.p) ∧
    Function.Injective (algebraMap (OrderedCompletion K.p) (OrderedLaurent K.p)) ∧
    Function.Bijective
      (AlgHom.prod (orderedLaurentRestrictLeft hcop) (orderedLaurentRestrictRight hcop)) ∧
    (∀ j : ℤ, j < -(W.m : ℤ) →
      (W.pairedSweep.map (algebraMap S[X] (OrderedCompletion K.p))).coeff j = 0) ∧
    IsUnit (Ideal.Quotient.mk
      (Ideal.map (algebraMap S[X] (OrderedCompletion K.p)) (W.widthIdeals (W.m - 2)))
      (W.pairedSweep.map (algebraMap S[X] (OrderedCompletion K.p))).leading) ∧
    IsUnit (Ideal.Quotient.mk
      (Ideal.map (algebraMap S[X] (OrderedLaurent K.p)) (W.widthIdeals (W.m - 2)))
      (W.pairedSweep.map (algebraMap S[X] (OrderedLaurent K.p))).leading) := by
  have hcomp := W.map_pairedSweep_regularization (algebraMap S[X] (OrderedCompletion K.p))
  have hlaur := W.map_pairedSweep_regularization (algebraMap S[X] (OrderedLaurent K.p))
  exact ⟨fun n => K.powIsIso n, fun h => K.recover_trunc h, K.completion_isAdicComplete,
    K.completion_to_laurent_injective,
    (K.coprime_completion_and_laurent_bijective hcop).2.1,
    hcomp.1, hcomp.2.2, hlaur.2.2⟩

private theorem collision_linearPassage_isIso
    {S : Type u} [CommRing S] {A : Type*} [Ring A] [Algebra S[X] A]
    [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (passages : List (LinearPassage S A))
    (hcenters : ∀ p ∈ passages, IsIso (η.app (collisionFibre (X - C p.center)))) :
    IsIso (η.app (collisionFibre (passages.map (fun p => X - C p.center)).prod)) := by
  induction passages with
  | nil =>
    exact collision_list_isIso η [] (fun _ h => nomatch h)
  | cons p ps ih =>
    exact collision_product_isIso η (monic_X_sub_C p.center)
      (ih fun q hq => hcenters q (List.mem_cons_of_mem _ hq))
      (hcenters p List.mem_cons_self)

/-- **Linear passage clearing at collision order + bar cap compression:**
Given a `FilteredBarCapCompressionPackage` `B` on `barTensor M L` with insertion algebra `B.Alg`,
an `B.Alg[X]`-algebra structure on `Module.End k (barTensor M L).H`, and a finite list of
`LinearPassage B.Alg (Module.End k (barTensor M L).H)` operators:
1. Multiplying the composite of the passages by the product of their linear collision factors
   `∏ (X - C p.center)` yields the composite of their regular numerators
   (via `linearPassage_listProd_regularized`).
2. Whenever every passage center `z` yields an invertible comparison on `collisionFibre (X - C z)`
   for a triangulated transformation `η`, `η` is invertible on the combined collision quotient
   `collisionFibre (passages.map (fun p => X - C p.center)).prod` (via `collision_list_isIso`).
3. Left and right bar-end localizations agree via `B.localizedEquiv` and `B.isUnit_left_iff_right`
   (Paper F §§3.5, 4.4, 5.2–5.3, l.2524–2543, 2812–2824, 3161–3176). -/
theorem linearPassage_collision_clearing_and_bar_localization
    {k : Type} [CommRing k] {C_dg : DGCat k} {M : C_dg.RightModule} {L : C_dg.LeftModule}
    {ι : Type*}
    (B : FilteredBarCapCompressionPackage M L ι)
    [Algebra B.Alg[X] (Module.End k (DGCat.barTensor M L).H)]
    (passages : List (LinearPassage B.Alg (Module.End k (DGCat.barTensor M L).H)))
    [HasDerivedCategory.{v} (ModuleCat.{0} B.Alg[X])]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : DerivedCategory (ModuleCat.{0} B.Alg[X]) ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (hcenters : ∀ p ∈ passages, IsIso (η.app (collisionFibre (X - C p.center)))) :
    algebraMap B.Alg[X] (Module.End k (DGCat.barTensor M L).H)
        (passages.map (fun p => X - C p.center)).prod *
        (passages.map (·.op)).prod =
      (passages.map (·.numerator)).prod ∧
    IsIso (η.app (collisionFibre (passages.map (fun p => X - C p.center)).prod)) ∧
    (∀ p : MvPolynomial ι k,
      IsUnit (evalBarEndLeft B.hcomm p) ↔ IsUnit (evalBarEndRight B.hcomm p)) ∧
    (∀ ξ : (DGCat.barTensor M L).H,
      B.localizedEquiv
          (LocalizedModule.mkLinearMap
            (B.denoms.map (evalInsertionLeft B.hcomm).toMonoidHom) _ ξ) =
        LocalizedModule.mkLinearMap
          (B.denoms.map (evalInsertionRight B.hcomm).toMonoidHom) _ ξ) :=
  ⟨linearPassage_listProd_regularized passages,
   collision_linearPassage_isIso η passages hcenters,
   fun p => B.isUnit_left_iff_right p,
   fun ξ => B.localizedEquiv_mkLinearMap ξ⟩

/-- **Combined summary across all four packages (`K`, `MW`, `E`, `B`, `W`):**
Given `K : CollisionFiltrationCompletionPackage`, `MW : MixedWeightCorrectionData`,
`E : CommutingEndLocalizationPackage`, `B : FilteredBarCapCompressionPackage`, and
`W : PoleBoundWidthRegularizationPackage`, combines:
1. `CollisionFiltrationCompletionPackage` (`K`) + `MixedWeightCorrectionData` (`MW`):
   short-exact monic filtration, finite-order isomorphisms and inverse recovery, thick-subcategory
   closure for monic lists, unique red homology corrections, and bijective coprime Laurent
   splitting.
2. `CommutingEndLocalizationPackage` (`E`):
   polynomial-difference local nilpotence, elementwise geometric-series invertibility, and
   intertwining left/right localized-module equivalence.
3. `FilteredBarCapCompressionPackage` (`B`):
   exhaustive bar-length filtration and associated-graded cohomology identification, left/right
   bar-end unit equivalence, and localized bar cohomology equivalence.
4. `PoleBoundWidthRegularizationPackage` (`W`) + `AdjacentPassageSquare` (`Sq`):
   paired balanced-sweep pole bound and leading unit modulo lower width, residue constancy test,
   adjacent passage-cone factorization and homotopy-category inversion modulo mixed corners,
   and bijective/invertible action under filtration-lowering perturbations
(Paper F §§3.5–3.6, 4.1–4.2, 4.4, 5.2–5.3). -/
theorem collision_width_cap_master_assembly
    -- Package 1: Collision filtration, reduction, completion, and mixed-weight corrections
    {S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [IsTriangulated D]
    (K : CollisionFiltrationCompletionPackage S D)
    {q : S[X]} (hcop : IsCoprime K.p q)
    (Q : ObjectProperty D)
    (hKQ : ExoticS4.Strict.LowerWidth.thick Q (K.F.obj (collisionFibre K.p)))
    {I J H : Type*} [AddCommGroup H]
    (MW : MixedWeightCorrectionData S I J H)
    -- Package 2: Commuting-end localization
    {R_loc M_loc ι_loc : Type*} [CommRing R_loc] [AddCommGroup M_loc] [Module R_loc M_loc]
    (E : CommutingEndLocalizationPackage R_loc M_loc ι_loc)
    -- Package 3: Filtered bar cap compression
    {k : Type} [CommRing k] {C_dg : DGCat k} {M_bar : C_dg.RightModule} {L_bar : C_dg.LeftModule}
    {ι_bar : Type*}
    (B : FilteredBarCapCompressionPackage M_bar L_bar ι_bar)
    -- Package 4: Pole-bound width regularization and adjacent passage cone
    {R_w C_m : Type*} [CommRing R_w] [Category* C_m] [Preadditive C_m] [MonoidalCategory C_m]
    [MonoidalPreadditive C_m] [Linear R_w C_m] [MonoidalLinear R_w C_m]
    (W : PoleBoundWidthRegularizationPackage R_w C_m)
    {C_ch : Type*} [Category* C_ch] [Preadditive C_ch] [HasZeroObject C_ch]
    [HasBinaryBiproducts C_ch]
    (Sq : AdjacentPassageSquare C_ch)
    (P_tri : ObjectProperty (HomotopyCategory C_ch (.up ℤ))) [P_tri.IsTriangulated]
    (hSqA : P_tri ((HomotopyCategory.quotient C_ch (.up ℤ)).obj Sq.A))
    (hSqE : P_tri ((HomotopyCategory.quotient C_ch (.up ℤ)).obj Sq.E)) :
    -- (1) Collision filtration, thick reduction, weight correction, and coprime Laurent splitting
    ((∀ n : ℕ, (collisionLayer K.p (K.p ^ n)).ShortExact ∧
        IsIso (K.η.app (collisionFibre (K.p ^ n))) ∧
        ExoticS4.Strict.LowerWidth.thick Q (K.F.obj (collisionFibre (K.p ^ n))) ∧
        ExoticS4.Strict.LowerWidth.thick Q (K.G.obj (collisionFibre (K.p ^ n)))) ∧
      Function.Bijective
        (AlgHom.prod (orderedLaurentRestrictLeft hcop) (orderedLaurentRestrictRight hcop)) ∧
      (∀ b : H, (∃ c : H, c + c = b) → ∃! r : H, b + (r + r) = 0)) ∧
    -- (2) Commuting-end polynomial nilpotence, unit transfer, and localized-module equivalence
    ((∀ p : MvPolynomial ι_loc R_loc,
        E.evalLeft p - E.evalRight p ∈ nilScalarIdeal R_loc M_loc ∧
        (IsUnit (E.actLeft p) ↔ IsUnit (E.actRight p))) ∧
      (∀ x : M_loc,
        E.localizedEquiv
            (LocalizedModule.mkLinearMap (E.denoms.map E.evalLeft.toMonoidHom) M_loc x) =
          LocalizedModule.mkLinearMap (E.denoms.map E.evalRight.toMonoidHom) M_loc x)) ∧
    -- (3) Filtered bar cap compression and localized bar cohomology equivalence
    ((∀ p : MvPolynomial ι_bar k,
        (∀ ξ : (DGCat.barTensor M_bar L_bar).H,
          ∃ N : ℕ, ((evalBarEndLeft B.hcomm p - evalBarEndRight B.hcomm p) ^ N) ξ = 0) ∧
        (IsUnit (evalBarEndLeft B.hcomm p) ↔ IsUnit (evalBarEndRight B.hcomm p))) ∧
      (∀ ξ : (DGCat.barTensor M_bar L_bar).H,
        B.localizedEquiv
            (LocalizedModule.mkLinearMap
              (B.denoms.map (evalInsertionLeft B.hcomm).toMonoidHom) _ ξ) =
          LocalizedModule.mkLinearMap
            (B.denoms.map (evalInsertionRight B.hcomm).toMonoidHom) _ ξ)) ∧
    -- (4) Pole-bound width regularization, residue constancy, and adjacent passage cone
    ((∀ j : ℤ, j < -(W.m : ℤ) → W.pairedSweep.coeff j = 0) ∧
      IsUnit (Ideal.Quotient.mk (W.widthIdeals (W.m - 2)) W.pairedSweep.leading) ∧
      (∀ (j : ℤ), (HahnSeries.single j W.pairedSweep.leading : LaurentSeries R_w).coeff (-1) =
        if j = -1 then W.pairedSweep.leading else 0) ∧
      Sq.upperMap =
        (CochainComplex.mappingCone.triangle Sq.w).mor₃ ≫
          CochainComplex.mappingCone.inr (Sq.a⟦(1 : ℤ)⟧') ∧
      P_tri.trW ((HomotopyCategory.quotient C_ch (.up ℤ)).map Sq.upperMap)) :=
  ⟨⟨fun n => ⟨K.layerShortExact n, K.powIsIso n, K.thick_pow Q hKQ n,
      K.thick_pow_target Q hKQ n⟩,
    (K.coprime_completion_and_laurent_bijective hcop).2.1,
    fun b hb => MW.exists_unique_red_correction b hb⟩,
   ⟨fun p => ⟨E.poly_diff_mem_nilScalarIdeal p, E.isUnit_act_iff p⟩,
    fun x => E.localizedEquiv_mkLinearMap x⟩,
   ⟨fun p => ⟨B.poly_diff_locallyNilpotent p, B.isUnit_left_iff_right p⟩,
    fun ξ => B.localizedEquiv_mkLinearMap ξ⟩,
   ⟨fun j hj => W.coeff_below_zero j hj,
    W.paired_leading_isUnit_mod,
    fun j => residue_constant_test R_w W.pairedSweep.leading j,
    Sq.upperMap_eq,
    Sq.upperMap_mem_trW P_tri hSqA hSqE⟩⟩

end MasterAssembly

end ExoticS4.SweepAlgebra.CollisionWidthCapAssembly
