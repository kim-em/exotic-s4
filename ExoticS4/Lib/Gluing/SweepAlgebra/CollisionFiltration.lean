module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The monic filtration on the auxiliary weight

For F l.2122–2149 and 2524–2543 the old-end comparison is tested on
successive quotients by a single linear factor. Work before localization.
Repeated centers are allowed, also over a base with zero divisors.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra

open Polynomial CategoryTheory

variable {R : Type*} [CommRing R]

/-- The auxiliary coefficient module modulo the displayed denominator (F l.2524–2533). -/
abbrev CollisionQuotient (p : R[X]) := R[X] ⧸ (R[X] ∙ p)

/-- Multiplication by the new factor identifies the preceding quotient with
the kernel of reduction to that factor (F l.2530–2533). -/
def collisionLayerIn (w p : R[X]) :
    CollisionQuotient p →ₗ[R[X]] CollisionQuotient (w * p) :=
  Submodule.liftQSpanSingleton p (((R[X] ∙ (w * p)).mkQ).comp
    (LinearMap.mulLeft R[X] w)) (by
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _))

/-- Reduction modulo the new factor (F l.2530–2533). -/
def collisionLayerOut (w p : R[X]) :
    CollisionQuotient (w * p) →ₗ[R[X]] CollisionQuotient w :=
  Submodule.liftQSpanSingleton (w * p) (R[X] ∙ w).mkQ (by
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr ⟨p, mul_comm _ _⟩))


/-- A polynomial class reduces to zero precisely when it comes from the
preceding quotient by multiplication (F l.2530–2533). -/
theorem collisionLayer_exact (w p : R[X]) :
    Function.Exact (collisionLayerIn w p) (collisionLayerOut w p) := by
  rintro ⟨x⟩
  exact ⟨fun h => (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp h)).elim
    (fun y hy => ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk
      ((mul_comm w y).trans hy)⟩),
    fun ⟨y, hy⟩ => (congrArg (collisionLayerOut w p) hy).symm.trans (by
      obtain ⟨a, rfl⟩ := (R[X] ∙ p).mkQ_surjective y
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr
        ⟨a, mul_comm _ _⟩))⟩


/-- The left arrow is injective over any coefficient ring when the new
factor is monic, including a repeated factor (F l.2530–2533). -/
theorem collisionLayerIn_injective {w : R[X]} (hw : w.Monic) (p : R[X]) :
    Function.Injective (collisionLayerIn w p) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x⟩ hx
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp hx)
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr
    ⟨q, hw.isRegular.left ((mul_left_comm w q p).trans hq)⟩)


/-- The factor filtration in the category of polynomial modules
(F l.2530–2533). The maps are polynomial-linear, even at coincident centers. -/
abbrev collisionLayer (w p : R[X]) : ShortComplex (ModuleCat R[X]) :=
  ModuleCat.shortComplexOfCompEqZero (collisionLayerIn w p) (collisionLayerOut w p)
    (collisionLayer_exact w p).linearMap_comp_eq_zero

theorem collisionLayer_shortExact {w : R[X]} (hw : w.Monic) (p : R[X]) :
    (collisionLayer w p).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (collisionLayer_exact w p)
    (collisionLayerIn_injective hw p) (by
      rintro ⟨x⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩)


open Limits Pretriangulated

universe u v

variable {S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]

/-- The monic quotient as a derived base-change input (F l.2524–2533). -/
abbrev collisionFibre (p : S[X]) : DerivedCategory (ModuleCat.{u} S[X]) :=
  (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of S[X] (CollisionQuotient p))

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D}
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (η : F ⟶ G) [NatTrans.CommShift η ℤ]

private def collisionTriangleMap (T : Triangle (DerivedCategory (ModuleCat.{u} S[X]))) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := η.app _
  hom₂ := η.app _
  hom₃ := η.app _
  comm₁ := η.naturality _
  comm₂ := η.naturality _
  comm₃ := by
    simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Category.assoc, NatTrans.shift_app_comm,
      NatTrans.naturality_assoc]

/-- Extend an old-end comparison from two monic layers to their product
using the actual distinguished triangle of the coefficient modules
(F l.2132–2136, 2530–2534). -/
theorem collision_product_isIso {w p : S[X]} (hw : w.Monic)
    (hp : IsIso (η.app (collisionFibre p))) (h : IsIso (η.app (collisionFibre w))) :
    IsIso (η.app (collisionFibre (w * p))) :=
  let seq := collisionLayer_shortExact hw p
  isIso₂_of_isIso₁₃ (collisionTriangleMap η seq.singleTriangle)
    (F.map_distinguished _ seq.singleTriangle_distinguished)
    (G.map_distinguished _ seq.singleTriangle_distinguished) hp h


private theorem collisionFibre_one_isZero : IsZero (collisionFibre (1 : S[X])) :=
  (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
    (Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := S[X]))))

/-- An exact comparison on all the single-center reductions is an equivalence
at every finite order. The list may repeat each center arbitrarily many
times, so it includes the quotients by every power of the sweep divisor
(F l.2524–2543). The two functors take derived scalar extension of the
specified Hom complexes in the coefficient argument. -/
theorem collision_list_isIso (centers : List S)
    (h : ∀ z ∈ centers, IsIso (η.app (collisionFibre (X - C z)))) :
    IsIso (η.app (collisionFibre ((centers.map (fun z => X - C z)).prod))) := by
  induction centers with
  | nil =>
    exact (F.map_isZero collisionFibre_one_isZero).isIso
      (G.map_isZero collisionFibre_one_isZero) _
  | cons z zs ih =>
    exact collision_product_isIso η (monic_X_sub_C z)
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha)) (h z List.mem_cons_self)

/-- Recovering a cleared class and reducing at the selected center commute.
The reduction is the actual quotient map. Repetition of the selected center
in the preceding denominator is allowed (F l.2530–2546, 2814–2827). -/
theorem collision_recover_at_center (z : S) (p : S[X])
    (hp : IsIso (η.app (collisionFibre p))) (hz : IsIso (η.app (collisionFibre (X - C z)))) :
    letI := collision_product_isIso η (monic_X_sub_C z) hp hz
    let reduce := (DerivedCategory.singleFunctor _ 0).map (ModuleCat.ofHom
      (collisionLayerOut (X - C z) p))
    G.map reduce ≫ inv (η.app (collisionFibre (X - C z))) =
      inv (η.app (collisionFibre ((X - C z) * p))) ≫ F.map reduce := by
  let := collision_product_isIso η (monic_X_sub_C z) hp hz
  exact (IsIso.comp_inv_eq _).mpr (by simp [η.naturality])


/-- The old-end comparison on a split mixed summand, including its inverse.
Apply to the finite-order comparison above. Compatibility is tested on the
doubled blue network before splitting (F l.2288–2293, 2314–2335). -/
@[simps]
def collisionRetractIso {B : Type*} [Category* B] {U V U' V' : B}
    (e : U ≅ V) (old : Retract U' U) (added : Retract V' V)
    (h : CommSq (old.r ≫ old.i) e.hom e.hom (added.r ≫ added.i)) : U' ≅ V' where
  hom := old.i ≫ e.hom ≫ added.r
  inv := added.i ≫ e.inv ≫ old.r
  hom_inv_id := by
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Retract.retract_assoc,
      Retract.retract] using congrArg (fun a => old.i ≫ a ≫ e.inv ≫ old.r) h.w.symm
  inv_hom_id := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Retract.retract_assoc,
      Retract.retract] using congrArg (fun a => added.i ≫ a ≫ e.hom ≫ added.r) h.vert_inv.w.symm

end ExoticS4.SweepAlgebra
