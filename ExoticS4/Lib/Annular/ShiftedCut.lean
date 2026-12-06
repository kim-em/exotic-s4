module

public import ExoticS4.Lib.Annular.CutFiber
public import ExoticS4.Lib.Annular.EvenShift
public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings

/-!
# Evaluation at the shifted geometric labels

A single dg gluing functor from the cut model, quasi-fully faithful on the
label tests, transports the cut coefficient by derived induction. The
even shift changes each bar word at its endpoint and preserves perverse
degree (X 3934–3938, 3982–3996, 4214–4222, 4294–4302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory DGCat

variable {k : Type} [Field k] {C D : DGCat k}

/-- Identity on the underlying space of the regraded first bar endpoint. -/
abbrev shiftEndpoint (M : C.RightModule) (j : ℤ) (c : C.Obj) :
    (M.obj c).V →ₗ[k] ((M.evenShift j).obj c).V := LinearMap.id

/-- Inverse identity for the regraded first bar endpoint. -/
abbrev unshiftEndpoint (M : C.RightModule) (j : ℤ) (c : C.Obj) :
    ((M.evenShift j).obj c).V →ₗ[k] (M.obj c).V := LinearMap.id

/-- The same two-sided bar word with its first endpoint regraded. -/
def evenShiftBar (M : C.RightModule) (L : C.LeftModule) (j : ℤ) :
    GComplex.Hom ((barTensor M L).evenShift j) (barTensor (M.evenShift j) L) where
  f := barMapFirst (shiftEndpoint M j) L
  comm := by
    change barMapFirst (shiftEndpoint M j) L ∘ₗ (barTensor M L).d = _
    have hz : barMapFirst (M := M) (M' := M.evenShift j) 0 L = 0 :=
      (barMapFirstLinear M (M.evenShift j) L).map_zero
    simpa only [hz, zero_add] using (barMapFirst_d (shiftEndpoint M j) 0 (shiftEndpoint M j)
      (fun _ x => (zero_add _).symm) (fun _ _ => rfl) (fun _ _ _ _ => rfl) L).symm
  deg_le h q x hx := by
    change barMapFirst (shiftEndpoint M j) L x ∈ (barTensor (M.evenShift j) L).deg h q
    simpa only [show -(2 * j) + (h + 2 * j) = h by omega, show 2 * j + (q - 2 * j) = q by omega]
      using barMapFirst_bideg (-(2 * j)) (2 * j) (shiftEndpoint M j)
        (fun c a b y hy => show y ∈ (M.obj c).deg (-(2 * j) + a + 2 * j) (2 * j + b - 2 * j)
          from by simpa only [show -(2 * j) + a + 2 * j = a by omega,
            show 2 * j + b - 2 * j = b by omega] using hy)
        L (h + 2 * j) (q - 2 * j) x hx

/-- Regrading the endpoint is invertible at every bar length. -/
theorem evenShiftBar_bijective (M : C.RightModule) (L : C.LeftModule) (j : ℤ) :
    Function.Bijective (evenShiftBar M L j).f :=
  let inv := barMapFirst (unshiftEndpoint M j) L
  let left : Function.LeftInverse inv (evenShiftBar M L j).f := fun x =>
    LinearMap.congr_fun ((barMapFirst_comp (unshiftEndpoint M j) (shiftEndpoint M j) L).trans
      (barMapFirst_id M L)) x
  let right : Function.RightInverse inv (evenShiftBar M L j).f := fun x =>
    LinearMap.congr_fun ((barMapFirst_comp (shiftEndpoint M j) (unshiftEndpoint M j) L).trans
      (barMapFirst_id (M.evenShift j) L)) x
  ⟨left.injective, right.surjective⟩

/-- The underlying perverse cohomology forgets the internal translate. -/
def forgetEvenShift (A : GComplex k) (j n : ℤ) :
    ModuleCat.of k ↥((A.evenShift j).Hδ n) ≅ ModuleCat.of k ↥(A.Hδ n) :=
  (LinearEquiv.ofEq _ _ (A.Hδ_evenShift j n)).toModuleIso

/-- A shift of a represented pure label has the same fiber in each perverse
degree after the internal grading is forgotten. -/
def shiftedCutFiber (L : C.LeftModule) (n : ℤ) (a : C.Obj) (j : ℤ) :
    (derivedCutFiber L n).obj (C.shiftedRepresentable a j) ≅ ModuleCat.of k ↥((L.obj a).Hδ n) :=
  (Localization.fac (cutBarFiber L n) (cutBarFiber_inverts L n) C.rightModuleQuasiIso.Q).app
    ((C.coyoneda a).evenShift j) ≪≫
  (perverseIso (evenShiftBar (C.coyoneda a) L j)
    ((evenShiftBar _ _ _).quasiIso_of_bijective (evenShiftBar_bijective _ _ _)) n).symm ≪≫
  forgetEvenShift _ j n ≪≫
  perverseIso (coyonedaAug L a) (coyonedaAug_quasiIso L a) n

/-- From one coherent cut functor to the actual annulus, compute the derived
fiber of each shifted label using only its incoming cut Hom comparisons.
The coefficient `L` lives on the cut model. -/
def shiftedGeometricCutFiber (glue : DGFunctor C D) (L : C.LeftModule) (a : C.Obj)
    (compare : ∀ b, (glue.map b a).QuasiIso) (j n : ℤ) :
    (derivedCutFiber (glue.induceLeft L) n).obj (D.shiftedRepresentable (glue.obj a) j) ≅
      ModuleCat.of k ↥((L.obj a).Hδ n) :=
  shiftedCutFiber (glue.induceLeft L) n (glue.obj a) j ≪≫
  (perverseIso (barMapRight (glue.coyonedaMap a) L)
    (barMapRight_quasiIso _ L compare) n).symm ≪≫
  perverseIso (coyonedaAug L a) (coyonedaAug_quasiIso L a) n

end ExoticS4.Annular
