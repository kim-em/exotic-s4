/- Quantum framing transport for local movie certificates (F l.1282–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation
public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Shift

/-!
# Simultaneous quantum shifts of local movie calculations

The shift functor changes the stored quantum labels and retains every foam matrix.
Thus it transports a proved comparison and its coefficient tests without altering
its scalar. This is algebraic framing bookkeeping (F l.1282–1283), not geometric
realization of a twist, reversal of blue orientation, or a mirror comparison.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.FoamCat
open CategoryTheory
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- Simultaneously shifting source and target leaves the actual degree-zero Hom
module unchanged, including its integral coefficient lattice. -/
def shiftHomEquiv (X Y : FoamCat P k C) (n : ℤ) :
    (shiftObj X n ⟶ shiftObj Y n) ≃ₗ[k] (X ⟶ Y) where
  toFun f := homMk f.val (f.property.of_eq (by dsimp [shiftObj]; omega))
  invFun f := shiftMap n f
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Undo a simultaneous shift on a single-term chain map. -/
def unshiftSingle {X Y : FoamCat P k C} (n : ℤ)
    (φ : Cx.single (shiftObj X n) 0 ⟶ Cx.single (shiftObj Y n) 0) :
    Cx.single X 0 ⟶ Cx.single Y 0 :=
  Cx.singleMap (shiftHomEquiv X Y n (φ.f () ())) 0

/-- Shift the sole entry of a single-term chain map. -/
def shiftSingle {X Y : FoamCat P k C} (n : ℤ)
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    Cx.single (shiftObj X n) 0 ⟶ Cx.single (shiftObj Y n) 0 :=
  Cx.singleMap (shiftMap n (φ.f () ())) 0

/-- No matrix information is lost on shifting and unshifting. -/
@[simp] theorem shiftSingle_unshiftSingle {X Y : FoamCat P k C} (n : ℤ)
    (φ : Cx.single (shiftObj X n) 0 ⟶ Cx.single (shiftObj Y n) 0) :
    shiftSingle n (unshiftSingle n φ) = φ :=
  Cx.single_entry_ext (Subtype.ext rfl)

/-- The reverse round trip retains the original single-term map. -/
@[simp] theorem unshiftSingle_shiftSingle {X Y : FoamCat P k C} (n : ℤ)
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    unshiftSingle n (shiftSingle n φ) = φ :=
  Cx.single_entry_ext (Subtype.ext rfl)

/-- The quantum shift retains scalar multiplication of the actual chain maps. -/
@[simp] theorem shiftSingle_smul {X Y : FoamCat P k C} (n : ℤ) (c : k)
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    shiftSingle n (Cx.smulMap c φ) = Cx.smulMap c (shiftSingle n φ) :=
  Cx.single_entry_ext (Subtype.ext rfl)

/-- The inverse shift retains the same coefficient-ring scalar. -/
@[simp] theorem unshiftSingle_smul {X Y : FoamCat P k C} (n : ℤ) (c : k)
    (φ : Cx.single (shiftObj X n) 0 ⟶ Cx.single (shiftObj Y n) 0) :
    unshiftSingle n (Cx.smulMap c φ) = Cx.smulMap c (unshiftSingle n φ) :=
  Cx.single_entry_ext (Subtype.ext rfl)

/-- The identity generator is unchanged by adding a common framing shift. -/
@[simp] theorem shiftSingle_id (X : FoamCat P k C) (n : ℤ) :
    shiftSingle n (𝟙 (Cx.single X 0)) = 𝟙 (Cx.single (shiftObj X n) 0) := by
  exact Cx.single_entry_ext (Subtype.ext (by
    simp only [shiftSingle, Cx.singleMap, Cx.id_f, Cx.single, Mat_.id_apply_self,
      shiftMap, shiftObj, id_val]))

/-- Transport every part of a proved local Hom certificate, including its scalar
functional. No new lattice bound is assumed by the construction. -/
def shiftSimple {X Y : FoamCat P k C} (n : ℤ)
    (S : Cx.SimpleLocalHom (k := k) (Cx.single X 0) (Cx.single Y 0)) :
    Cx.SimpleLocalHom (k := k) (Cx.single (shiftObj X n) 0)
      (Cx.single (shiftObj Y n) 0) where
  generator := shiftSingle n S.generator
  spans φ := (S.spans (unshiftSingle n φ)).imp fun c hc =>
    .of_eq ((shiftSingle_unshiftSingle n φ).symm.trans
      ((congrArg (shiftSingle n) (Cx.single_homotopic_eq hc)).trans
        (shiftSingle_smul n c S.generator)))
  coefficient φ := S.coefficient (unshiftSingle n φ)
  coefficient_homotopic h := congrArg (fun φ => S.coefficient (unshiftSingle n φ))
    (Cx.single_homotopic_eq h)
  coefficient_smul c := by
    simpa only [unshiftSingle_smul, unshiftSingle_shiftSingle] using S.coefficient_smul c

/-- The reverse transport makes the statement an equivalence, rather than merely
an implication to a more permissive generic-fibre coefficient ring. -/
def unshiftSimple {X Y : FoamCat P k C} (n : ℤ)
    (S : Cx.SimpleLocalHom (k := k) (Cx.single (shiftObj X n) 0)
      (Cx.single (shiftObj Y n) 0)) :
    Cx.SimpleLocalHom (k := k) (Cx.single X 0) (Cx.single Y 0) where
  generator := unshiftSingle n S.generator
  spans φ := (S.spans (shiftSingle n φ)).imp fun c hc =>
    .of_eq ((unshiftSingle_shiftSingle n φ).symm.trans
      ((congrArg (unshiftSingle n) (Cx.single_homotopic_eq hc)).trans
        (unshiftSingle_smul n c S.generator)))
  coefficient φ := S.coefficient (shiftSingle n φ)
  coefficient_homotopic h := congrArg (fun φ => S.coefficient (shiftSingle n φ))
    (Cx.single_homotopic_eq h)
  coefficient_smul c := by
    simpa only [shiftSingle_smul, shiftSingle_unshiftSingle] using S.coefficient_smul c

/-- The inverse transport also retains the identity generator. -/
@[simp] theorem unshiftSingle_id (X : FoamCat P k C) (n : ℤ) :
    unshiftSingle n (𝟙 (Cx.single (shiftObj X n) 0)) = 𝟙 (Cx.single X 0) :=
  (congrArg (unshiftSingle n) (shiftSingle_id X n).symm).trans
    (unshiftSingle_shiftSingle n _)

/-- The rank-one certificate with identity generator is independent of the common
quantum framing offset. In particular, shifts do not weaken the integral Hom bound. -/
theorem crossinglessCertificate_shift_iff (X : FoamCat P k C) (n : ℤ) :
    CrossinglessCertificateTarget (shiftObj X n) ↔ CrossinglessCertificateTarget X :=
  ⟨fun ⟨S, hS⟩ => ⟨unshiftSimple n S,
      (congrArg (unshiftSingle n) hS).trans (unshiftSingle_id X n)⟩,
    fun ⟨S, hS⟩ => ⟨shiftSimple n S,
      (congrArg (shiftSingle n) hS).trans (shiftSingle_id X n)⟩⟩

/-- Every single-term coefficient, not only a selected pigment state, is retained. -/
theorem singleCoefficient_shift (X : FoamCat P k C) (n : ℤ) (σ : X.E → Bool)
    (φ : Cx.single X 0 ⟶ Cx.single X 0) :
    singleCoefficient (shiftObj X n) σ (shiftSingle n φ) = singleCoefficient X σ φ := rfl

/-- Whole-complex framing transport retains every actual matrix entry. This also
applies after a specified curl/bigon cancellation and in arbitrary exteriors. -/
theorem movieCoefficient_shift {K L : Cx (FoamCat P k C)} (n : ℤ)
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (φ : K ⟶ L) :
    movieCoefficient (K := (shiftCx n).obj K) (L := (shiftCx n).obj L)
      i j σ τ ((shiftCx n).map φ) = movieCoefficient i j σ τ φ := rfl

end ExoticS4.Gl2.Tangle.FoamCat
