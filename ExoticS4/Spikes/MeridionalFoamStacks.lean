module

public import ExoticS4.Lib.Annular.MeridionalCollarReduction
public import ExoticS4.Lib.Annular.ConeBankFaces
public import ExoticS4.Spikes.MeridionalCylinderReading
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Stationary and nonclosed inputs in the physical movie presentation

Compute the four-foot cylinder from its two meridional matchings and the
two orders of disjoint odd foam arrows. The lift index and both foam
coefficients are retained. The target is the complex of the chosen physical
presentation, before the exterior coend of F 358–368.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MeridionalFoamStacks

open Annular.MeridionalCut MeridionalCylinderReading AnnularSaddles CategoryTheory
open Gl2 Gl2.Tangle DGCat GComplex TensorProduct
open scoped unitInterval ExoticS4.FramedLift Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The degree-zero singular simplex of a specified marking (F 578–586). -/
def markingPoint {W : TopCat.{0}} (w : W) : (TopCat.toSSet.obj W) _⦋0⦌ :=
  ⟨TopCat.ofHom (ContinuousMap.const _ w)⟩

section Cylinder

variable (hT : Transcendental k P.teeVal) (b : Matching 2)
local notation "disk" => Gl2.Annular.matchingDisk hT b
local notation "𝒥" => DGCat.tensor disk disk
local notation "ω" => ((nested, nested) : Matching 2 × Matching 2)

variable (T : ThomModel) {p q : Disk} (R₀ : ℝ)
  (hp : ‖(p : ℂ)‖ < R₀) (hq : ‖(q : ℂ)‖ < R₀) (hne : p ≠ q)
local notation "S" => coreCylinder p q

/-- Value of the stationary product cylinder in the chosen presentation.
Its lift is the signed integral lift with the ordered positive and negative
feet and its two disk coefficients are the nested identities (X 1748–1760). -/
def cylinderValue : ((foamChains (TopCat.of (FramedLift T S)) ((𝒥).Hom ω ω) 0).X 0).X 0 :=
  foamSimplex (markingPoint (W := TopCat.of (FramedLift T S))
    (coreCylinderLift p q R₀ hp hq hne T)) ⟨(𝒥).id ω, (𝒥).id_deg ω⟩

/-- Recut the actual signed lift, insert a stationary collar, and sew.
The output is the specified cylinder with its original physical marking
(X 1752–1760, F 567–575). -/
theorem sew_cylinder (r : I) :
    let e := ChainIso.refl ((𝒥).Hom ω ω)
    let v := (⟨(𝒥).id ω, (𝒥).id_deg ω⟩ : ((𝒥).Hom ω ω).deg 0 0)
    let s := markingPoint (W := TopCat.of (FramedLift T S)) (coreCylinderLift p q R₀ hp hq hne T)
    let cut := movieGridIso T S r
    (((sewCollar (J := (disk).tensor disk) e T S r 0).f 0).f 0).hom
      (foamSimplex ((TopCat.toSSet.map cut.inv).app _ s)
        ⟨(reopenCollar (J := (disk).tensor disk) e).f v,
          (reopenCollar (J := (disk).tensor disk) e).deg_le 0 0 v.property⟩) =
      cylinderValue hT b T R₀ hp hq hne :=
  sewCollar_reopen (J := (disk).tensor disk) _ _ _ _ _ _

include hne in
/-- Reading the two stationary reduced foams on the two physical meridians
gives precisely the two factors of the displayed cylinder value. Each
matching is identified by paths in its own slice (X 1752–1760, 3982–3989). -/
theorem cylinder_coefficients (a c : Matching 2)
    (ha : ∀ i, JoinedIn (sectionAt p q (diskAt false p).1) (foot p q i) (foot p q (a.σ i)))
    (hc : ∀ i, JoinedIn (sectionAt p q (diskAt true p).1) (foot p q i) (foot p q (c.σ i))) :
    let ρ (v : Matching 2) := Gl2.Annular.MeridionalBank.read P hT b
      (𝟙 (Gl2.Annular.MeridionalBank.bank (k := k) P b v 0))
    ∃ h : (a, c) = ω,
      ((𝒥).castHom h h).f (ρ a ⊗ₜ[k] ρ c) = (𝒥).id ω := by
  obtain rfl := (matching_iff hne _ a).mp ha
  obtain rfl := (matching_iff hne _ c).mp hc
  exact ⟨rfl, congrArg₂ (fun f g => f ⊗ₜ[k] g)
    (MatchingModel.reducedDecode_id P hT _ 0) (MatchingModel.reducedDecode_id P hT _ 0)⟩

end Cylinder

section OddStacks

variable {F : Type} [Field F] [Algebra F R] [Nontrivial R]
  {B : Type} (Z : FoamCat P F B) (n : ℤ)

local notation "K" => Cx.single Z n
local notation "𝒟" =>
  FoamCat.dgCatOn (FoamCat.coneFamily (fun _ : Unit => K) (a := ()) (b := ()) (𝟙 K))
local notation "s₀" => (Sum.inr FoamCat.ConeExtension.shiftedSource : Unit ⊕ FoamCat.ConeExtension)
local notation "c₀" => (Sum.inr FoamCat.ConeExtension.cone : Unit ⊕ FoamCat.ConeExtension)
local notation "v₀" => FoamCat.matrixIncl (Cx.hShift K 1) (Cx.cone (𝟙 K)) (Cx.coneInclSource (𝟙 K))
local notation "δ" => GComplex.d (DGCat.Hom 𝒟 s₀ c₀) v₀

private theorem nonzero_square_tensor {V : Type} [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : v ⊗ₜ[F] v ≠ 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one F hv
  intro hz
  have eqn := congrArg
    (fun t => TensorProduct.rid F V (TensorProduct.map (LinearMap.id : V →ₗ[F] V) l t)) hz
  apply hv
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, hl, TensorProduct.rid_tmul,
    one_smul, map_zero] using eqn

/-- The two apertures may both carry differentials of actual cone inclusions.
The product of the two odd entries is nonzero. Interchanging their placements
gives its negative in the opposite time order (F 203–217, 354–368, 2587–2601). -/
theorem odd_cone_stacks :
    let J := (𝒟).tensor 𝒟
    let p : J.Obj := (s₀, s₀)
    let u : J.Obj := (c₀, c₀)
    let e := ChainIso.refl (J.Hom p u)
    let pair := barPair (J.coyoneda u) (J.yoneda p)
    let read := (readCollar (J := (𝒟).tensor 𝒟) e).f
    let left := read ((pair (c₀, s₀)).f (((𝒟).id c₀ ⊗ₜ δ) ⊗ₜ[F] (δ ⊗ₜ (𝒟).id s₀)))
    let right := read ((pair (s₀, c₀)).f ((δ ⊗ₜ (𝒟).id c₀) ⊗ₜ[F] ((𝒟).id s₀ ⊗ₜ δ)))
    right = δ ⊗ₜ[F] δ ∧ left = -right ∧ right ≠ 0 := by
  dsimp only
  have hd : δ ∈ ((𝒟).Hom s₀ c₀).deg (0 + 1) 0 :=
    ((𝒟).Hom s₀ c₀).d_deg 0 0 v₀ (FoamCat.matrixIncl_homog _ _ _ _ (Cx.coneInclSource_deg (𝟙 K)))
  rw [switchSlots 𝒟 𝒟 _ hd hd, signedCollarPair 𝒟 𝒟 (s₀, s₀) (s₀, c₀) (c₀, c₀)
    _ _ _ ((𝒟).id_deg c₀) ((𝒟).id_deg s₀)]
  simp only [zero_add, one_mul, zero_mul, Int.negOnePow_one, Int.negOnePow_zero,
    Units.val_neg, Units.val_one, neg_one_zsmul, one_smul, compL_id, id_compL,
    ChainIso.refl, Hom.id, LinearMap.id_apply, true_and]
  exact nonzero_square_tensor (F := F) (V := ((𝒟).Hom s₀ c₀).V)
    (Annular.PlanarStack.single_cone_letter_nonclosed (k := F) Z n)

/-- A single lifted simplex carrying the actual cone inclusion has nonzero
vertical boundary. This tests the passage from ordinary fillings in
F 578–586 to the enriched action used in F 354–355. -/
theorem marked_cone_nonclosed (T : ThomModel) (S : SurfaceData (I × SolidTorus)) {m : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of (FramedLift T S))) _⦋m⦌) :
    let A := (𝒟).Hom s₀ c₀
    let v : A.deg 0 0 := ⟨v₀, FoamCat.matrixIncl_homog _ _ _ _ (Cx.coneInclSource_deg (𝟙 K))⟩
    (((foamChains (TopCat.of (FramedLift T S)) A 0).X m).d 0 1).hom (foamSimplex s v) ≠ 0 :=
  fun hz => Annular.PlanarStack.single_cone_letter_nonclosed (k := F) Z n
    ((foamSimplex_closed_iff s _).mp hz)

end OddStacks

end ExoticS4.Spikes.MeridionalFoamStacks
