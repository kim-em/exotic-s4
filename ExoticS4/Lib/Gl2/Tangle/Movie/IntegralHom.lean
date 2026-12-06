/- Integral local foam Hom bounds (F l.1201–1232, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.ClosedStates
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction
public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.One

/-! # Integral rank-one local Hom models

The generated-lattice spanning theorem of `ClosedStates.lean` supplies the
actual matching endomorphism bound. A faithful coefficient map gives uniqueness,
so these Hom modules are linearly equivalent to the original coefficient ring.
The named curl strand is transported through the existing subdivision cylinder.
These results apply over the integers in characteristic zero. No arbitrary-web
rank-one claim is made; circle components remain subject to their delooping.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory Equiv Web
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- Scalar multiplication of the identity, as a linear map. -/
def scalarIdentity (X : FoamCat P k C) : k →ₗ[k] (X ⟶ X) :=
  LinearMap.toSpanSingleton k _ (𝟙 X)

/-- A constant admissible colouring detects scalars whenever the coefficient map is faithful. -/
theorem scalarIdentity_injective (X : FoamCat P k C)
    (hinj : Function.Injective (algebraMap k R)) : Function.Injective (scalarIdentity X) := by
  intro a b hab
  apply hinj
  have he := congrArg (fun f : X ⟶ X => f.val (fun _ => false) (fun _ => false)) hab
  simpa only [scalarIdentity, LinearMap.toSpanSingleton_apply, smul_val, id_val,
    Matrix.smul_apply, Algebra.smul_def, Web.proj_apply_self,
    chi_pos (show X.web.Adm (fun _ => false) from fun _ _ => rfl), mul_one] using he

/-- Turn a proved identity-spanning theorem into a base-Hom coordinate over the original ring. -/
def identityHomEquiv (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) : (X ⟶ X) ≃ₗ[k] k :=
  (LinearEquiv.ofBijective (scalarIdentity X)
    ⟨scalarIdentity_injective X hinj, fun f => (hspan f).imp fun _ hc => hc.symm⟩).symm

/-- The chosen base-Hom generator is the positive identity. -/
@[simp] theorem identityHomEquiv_symm_one (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) :
    (identityHomEquiv X hspan hinj).symm 1 = 𝟙 X := by
  simp [identityHomEquiv, scalarIdentity]

/-- Every degree-zero matching endomorphism spans integrally by identity (F l.1206–1211). -/
theorem matching_scalar {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (n : ℤ) (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P a n) :
    ∃ c : k, f = c • 𝟙 (MatchingModel.obj P a n) := by
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span a.perm
    (f.property.of_eq (show n - n = 0 from sub_self n))
  exact ⟨c, hom_ext hc⟩

/-- The actual matching endomorphism module is a free line over the original ring. -/
def matchingHomEquiv {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    (MatchingModel.obj P a n ⟶ MatchingModel.obj P a n) ≃ₗ[k] k :=
  identityHomEquiv _ (matching_scalar a n) hinj


/-- An explicit cylinder transports identity spanning between presentations. -/
theorem scalar_span_of_iso {X Y : FoamCat P k C} (e : X ≅ Y)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (g : Y ⟶ Y) :
    ∃ c : k, g = c • 𝟙 Y := by
  obtain ⟨c, hc⟩ := hspan (e.hom ≫ g ≫ e.inv)
  refine ⟨c, ?_⟩
  have he := congrArg (fun f : X ⟶ X => e.inv ≫ f ≫ e.hom) hc
  simpa [Category.assoc] using he

/-- The one-arc interval has only scalar degree-zero generated endomorphisms. -/
theorem curlCore_scalar (n : ℤ) (f : (curlCore (P := P) (k := k)).shiftBy n ⟶
    (curlCore (P := P) (k := k)).shiftBy n) :
    ∃ c : k, f = c • 𝟙 ((curlCore (P := P) (k := k)).shiftBy n) := by
  have hf : IsFoam P k (MatchingModel.web (1 : Perm Unit)) (MatchingModel.web 1) 0 f.val := by
    exact f.property.of_eq (sub_self _)
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span 1 hf
  exact ⟨c, hom_ext hc⟩

/-- Remove the internal arc using the proved curl subdivision cylinder, with any quantum shift. -/
theorem curlStrand_scalar (n : ℤ) (f : (curlStrand (P := P) (k := k)).shiftBy n ⟶
    (curlStrand (P := P) (k := k)).shiftBy n) :
    ∃ c : k, f = c • 𝟙 ((curlStrand (P := P) (k := k)).shiftBy n) :=
  scalar_span_of_iso (curlStrandIso n) (curlCore_scalar n) f

/-- The actual subdivided curl-strand endomorphism module is a free line. -/
def curlStrandHomEquiv (n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    ((curlStrand (P := P) (k := k)).shiftBy n ⟶ (curlStrand (P := P) (k := k)).shiftBy n) ≃ₗ[k] k :=
  identityHomEquiv _ (curlStrand_scalar n) hinj

/-- The displayed two-strand matching has the integral identity-spanning property. -/
theorem swapArcs_scalar (n : ℤ) (f : (swapArcs (P := P) (k := k)).shiftBy n ⟶
    (swapArcs (P := P) (k := k)).shiftBy n) :
    ∃ c : k, f = c • 𝟙 ((swapArcs (P := P) (k := k)).shiftBy n) := by
  have hf : IsFoam P k (MatchingModel.web (swap false true))
      (MatchingModel.web (swap false true)) 0 f.val := by
    exact f.property.of_eq (sub_self _)
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span (swap false true) hf
  exact ⟨c, hom_ext hc⟩

/-- The displayed two-strand matching has its actual original-ring Hom coordinate. -/
def swapArcsHomEquiv (n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    ((swapArcs (P := P) (k := k)).shiftBy n ⟶ (swapArcs (P := P) (k := k)).shiftBy n) ≃ₗ[k] k :=
  identityHomEquiv _ (swapArcs_scalar n) hinj


/-- A proved scalar expansion is unique under faithful coefficient descent. -/
theorem scalar_existsUnique (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (f : X ⟶ X) :
    ∃! c : k, f = c • 𝟙 X := by
  obtain ⟨c, hc⟩ := hspan f
  exact ⟨c, hc, fun d hd => scalarIdentity_injective X hinj (hd.symm.trans hc)⟩

/-- A proved integral Hom line supplies the single-term movie simplicity certificate. -/
def identitySimple (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (n : ℤ) :
    Cx.SimpleLocalHom (k := k) (Cx.single X n) (Cx.single X n) :=
  Cx.singleSimpleLocalHom n (identityHomEquiv X hspan hinj)

/-- The simplicity certificate retains the positive identity as its generator. -/
theorem identitySimple_generator (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (n : ℤ) :
    (identitySimple X hspan hinj n).generator = 𝟙 _ := by
  simp only [identitySimple, Cx.singleSimpleLocalHom, identityHomEquiv_symm_one]
  apply Cx.single_entry_ext
  simp only [Cx.singleMap, Cx.id_f, Cx.single, Mat_.id_apply_self]

/-- In characteristic zero, the matching base-Hom coordinate is an integral equivalence. -/
def matchingIntegralHomEquiv {E : Type} [Fintype E] [DecidableEq E] [CharZero R]
    (a : Arc P ℤ E) (n : ℤ) :
    (MatchingModel.obj P a n ⟶ MatchingModel.obj P a n) ≃ₗ[ℤ] ℤ :=
  matchingHomEquiv a n Int.cast_injective

/-- An admissible matrix entry is the faithful image of the integral Hom coordinate. -/
theorem identityHomEquiv_entry (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (f : X ⟶ X)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    f.val σ σ = algebraMap k R (identityHomEquiv X hspan hinj f) := by
  have hf : f = identityHomEquiv X hspan hinj f • 𝟙 X := by
    simpa only [identityHomEquiv_symm_one] using
      Cx.equiv_scalar_span (identityHomEquiv X hspan hinj) f
  conv_lhs => rw [hf]
  simp only [smul_val, id_val, Matrix.smul_apply, Algebra.smul_def,
    Web.proj_apply_self, chi_pos hσ, mul_one]

/-- The proved integral coordinate is one exactly when an admissible raw entry is one. -/
theorem identityHomEquiv_eq_one_iff (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (f : X ⟶ X)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    identityHomEquiv X hspan hinj f = 1 ↔ f.val σ σ = 1 := by
  rw [identityHomEquiv_entry X hspan hinj f σ hσ]
  exact ⟨fun h => h ▸ map_one _, fun h => hinj (h.trans (map_one _).symm)⟩

/-- An explicit target cylinder identifies mixed-presentation Hom with the source endomorphisms. -/
def homToEndOfIso {X Y : FoamCat P k C} (e : X ≅ Y) : (X ⟶ Y) ≃ₗ[k] (X ⟶ X) where
  toFun f := f ≫ e.inv
  invFun f := f ≫ e.hom
  left_inv f := by simp [Category.assoc]
  right_inv f := by simp [Category.assoc]
  map_add' f g := Preadditive.add_comp _ _ _ f g e.inv
  map_smul' a f := Linear.smul_comp _ _ _ a f e.inv

/-- The equal-degree base Hom bound with a concrete cylinder between the endpoints. -/
def localHomEquivOfIso {X Y : FoamCat P k C} (e : X ≅ Y)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) : (X ⟶ Y) ≃ₗ[k] k :=
  (homToEndOfIso e).trans (identityHomEquiv X hspan hinj)

/-- A complete matching certificate, with arbitrary quantum and homological shifts. -/
def matchingSimple {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) (q n : ℤ)
    (hinj : Function.Injective (algebraMap k R)) : Cx.SimpleLocalHom (k := k)
      (Cx.single (MatchingModel.obj P a q) n) (Cx.single (MatchingModel.obj P a q) n) :=
  identitySimple _ (matching_scalar a q) hinj n

/-- A complete certificate for the named subdivided interval used by the movie tools. -/
def curlStrandSimple (q n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (Cx.single ((curlStrand (P := P) (k := k)).shiftBy q) n)
      (Cx.single ((curlStrand (P := P) (k := k)).shiftBy q) n) :=
  identitySimple _ (curlStrand_scalar q) hinj n

/-- A complete certificate for the displayed two-strand matching. -/
def swapArcsSimple (q n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (Cx.single ((swapArcs (P := P) (k := k)).shiftBy q) n)
      (Cx.single ((swapArcs (P := P) (k := k)).shiftBy q) n) :=
  identitySimple _ (swapArcs_scalar q) hinj n

/-- The curl-strand certificate target is inhabited, including identity normalization. -/
theorem curlStrand_certificate (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    CrossinglessCertificateTarget ((curlStrand (P := P) (k := k)).shiftBy q) :=
  ⟨curlStrandSimple q 0 hinj, identitySimple_generator _ (curlStrand_scalar q) hinj 0⟩

/-- The previously open two-strand certificate target is inhabited. -/
theorem swapArcs_certificate (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    CrossinglessCertificateTarget ((swapArcs (P := P) (k := k)).shiftBy q) :=
  ⟨swapArcsSimple q 0 hinj, identitySimple_generator _ (swapArcs_scalar q) hinj 0⟩

/-- Over the integers, characteristic zero supplies faithful scalar descent for the curl. -/
theorem curlStrand_integral_certificate [CharZero R] (q : ℤ) :
    CrossinglessCertificateTarget ((curlStrand (P := P) (k := ℤ)).shiftBy q) :=
  curlStrand_certificate q Int.cast_injective

/-- The displayed two-strand certificate also holds over the integers. -/
theorem swapArcs_integral_certificate [CharZero R] (q : ℤ) :
    CrossinglessCertificateTarget ((swapArcs (P := P) (k := ℤ)).shiftBy q) :=
  swapArcs_certificate q Int.cast_injective

/-- Attach computed Gaussian/delooping programs to the proved matching Hom line. -/
theorem compare_matching_programs {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ) (hinj : Function.Injective (algebraMap k R))
    {K L : Cx (FoamCat P k E)}
    (r : Cx.ReductionToSingle (MatchingModel.obj P a q) n K)
    (s : Cx.ReductionToSingle (MatchingModel.obj P a q) n L) {φ ψ : K ⟶ L}
    (hφ : matchingHomEquiv a q hinj ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) = 1)
    (hψ : matchingHomEquiv a q hinj ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) = 1) :
    Cx.Homotopic φ ψ := r.compare_one s (matchingHomEquiv a q hinj) hφ hψ

/-- The curl-strand program comparison has no remaining base-Hom assumption. -/
theorem compare_curlStrand_programs (q n : ℤ) (hinj : Function.Injective (algebraMap k R))
    {K L : Cx (FoamCat P k Unit)}
    (r : Cx.ReductionToSingle ((curlStrand (P := P) (k := k)).shiftBy q) n K)
    (s : Cx.ReductionToSingle ((curlStrand (P := P) (k := k)).shiftBy q) n L) {φ ψ : K ⟶ L}
    (hφ : curlStrandHomEquiv q hinj ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) = 1)
    (hψ : curlStrandHomEquiv q hinj ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) = 1) :
    Cx.Homotopic φ ψ := r.compare_one s (curlStrandHomEquiv q hinj) hφ hψ

/-- The two-strand program comparison likewise uses the proved integral Hom bound. -/
theorem compare_swapArcs_programs (q n : ℤ) (hinj : Function.Injective (algebraMap k R))
    {K L : Cx (FoamCat P k Bool)}
    (r : Cx.ReductionToSingle ((swapArcs (P := P) (k := k)).shiftBy q) n K)
    (s : Cx.ReductionToSingle ((swapArcs (P := P) (k := k)).shiftBy q) n L) {φ ψ : K ⟶ L}
    (hφ : swapArcsHomEquiv q hinj ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) = 1)
    (hψ : swapArcsHomEquiv q hinj ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) = 1) :
    Cx.Homotopic φ ψ := r.compare_one s (swapArcsHomEquiv q hinj) hφ hψ


end ExoticS4.Gl2.Tangle.FoamCat
