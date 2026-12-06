module

public import ExoticS4.Spikes.AnnularHeartExtension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ExoticS4.Lib.Homological.DGCat.BankReading

/-!
# What the length-zero meridional tests can detect

The signed generators include the two-foot endomorphism disk of the positive
core (X 1752–1765, 3982–3996). Its barred dot survives at bidegree `(-1,2)`.
A chain endomorphism of this very matching complex can fix every ordinary
disk reading and every boundary while killing that generator. Thus the
remaining cyclic strings after the collar contraction at F 574–576 give
independent tests for an excision comparison.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MeridionalReadingKernel

open Gl2 Hochschild AnnularHeartExtension

private theorem erase_class {k : Type} [Field k] (K : GComplex k) (b : K.V)
    (hd : K.d b = 0) (hb : b ∈ K.deg (-1) 2)
    (boundary : ∀ x, K.proj (-1, 2) (K.d x) = 0) (nonzero : K.cls b hd ≠ 0) :
    ∃ f : GComplex.Hom K K, (∀ (q : ℤ) x, x ∈ K.deg 0 q → f.f x = x) ∧
      (∀ x, f.f (K.d x) = K.d x) ∧ f.f b = 0 ∧ (∀ x, f.f (f.f x) = f.f x) ∧ ¬ f.QuasiIso := by
  have hb0 : b ≠ 0 := fun e => nonzero ((K.cls_eq_zero_iff_exists b hd).mpr
    ⟨0, (map_zero _).trans e.symm⟩)
  obtain ⟨coord, coord_dot⟩ := Module.Projective.exists_dual_eq_one k hb0
  let coeff := coord ∘ₗ K.proj (-1, 2)
  let erase := LinearMap.id - coeff.smulRight b
  have erase_apply (x : K.V) : erase x = x - coeff x • b := rfl
  have fixes (x : K.V) : erase (K.d x) = K.d x := by
    simp only [erase_apply, coeff, LinearMap.comp_apply, boundary, map_zero,
      zero_smul, sub_zero]
  have away {h q : ℤ} {x : K.V} (hne : (h, q) ≠ (-1, 2)) (hx : x ∈ K.deg h q) :
      erase x = x := by
    simp only [erase_apply, coeff, LinearMap.comp_apply, K.proj_of_mem_ne hne hx,
      map_zero, zero_smul, sub_zero]
  let f : GComplex.Hom K K := {
    f := erase
    comm := LinearMap.ext fun x => (fixes x).trans (by simp [erase_apply, hd])
    deg_le := fun h q x hx => by
      by_cases he : (h, q) = (-1, 2)
      · cases he
        exact sub_mem hx (Submodule.smul_mem _ _ hb)
      · exact show erase x ∈ K.deg h q from (away he hx).symm ▸ hx }
  have kill : f.f b = 0 := by
    simp only [f, erase_apply, coeff, LinearMap.comp_apply, K.proj_of_mem (-1, 2) hb,
      coord_dot, one_smul, sub_self]
  have killH : f.mapH (K.cls b hd) = 0 := (f.mapH_cls b hd).trans
    ((K.cls_eq_zero_iff_exists _ _).mpr ⟨0, (map_zero _).trans kill.symm⟩)
  exact ⟨f, fun q _ hx => away (fun e => (by decide : (0 : ℤ) ≠ -1) (congrArg Prod.fst e)) hx,
    fixes, kill, fun x => show f.f (x - coeff x • b) = f.f x from by
      rw [map_sub, map_smul, kill, smul_zero, sub_zero],
    fun eqv => nonzero (eqv.1 (killH.trans (map_zero f.mapH).symm))⟩

private theorem no_incoming {k : Type} [Field k] (K : GComplex k) (hdeg : K.deg (-2) 2 = ⊥)
    (x : K.V) : K.proj (-1, 2) (K.d x) = 0 := by
  have hm : K.proj (-2, 2) x ∈ K.deg (-2) 2 := K.proj_mem (-2, 2) x
  have hz : K.proj (-2, 2) x = 0 := (Submodule.mem_bot k).mp (hdeg ▸ hm)
  exact (K.d_proj_shift (-2, 2) x).symm.trans ((congrArg K.d hz).trans (map_zero _))

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching 1)

local notation "D" => Gl2.Annular.matchingDisk hT r
local notation "A" => complex D
local notation "b" => tensor D (barredDot hT r)

/-- In the two-foot cut, every boundary has zero `(-1,2)` coordinate:
a primitive would need a length-two tensor of weight two (X 3982–3996). -/
theorem boundary_coordinate (x : (A).V) : (A).proj (-1, 2) ((A).d x) = 0 :=
  no_incoming A (no_primitive_degree hT r) x

/-- There is an actual chain map fixing every degree-zero disk tensor and
every boundary, including the signed length-one boundaries. It kills the
barred dot on chains and fails injectivity on cohomology (F 572–576,
X 3982–3996). -/
theorem exists_reading_killing_barredDot :
    ∃ f : GComplex.Hom A A,
      (∀ (q : ℤ) x, x ∈ (A).deg 0 q → f.f x = x) ∧
      (∀ x, f.f ((A).d x) = (A).d x) ∧ f.f b = 0 ∧ ¬ f.QuasiIso :=
  let ⟨f, h₀, hd, hb, _, he⟩ := erase_class A b (barredDot_closed hT r)
    (tensor_mem_degree (barredDot hT r))
    (boundary_coordinate hT r) (fun e => extensionClass_ne_zero hT r (Subtype.ext e))
  ⟨f, h₀, hd, hb, he⟩

/-- For the endomorphism erasing the barred dot, both sides of the residual
comparison cone retain an explicit cycle under every finite cut reduction.
The length-zero and boundary tests hold simultaneously (F 569–576, X 3982–3996). -/
theorem residual_cone_two_obstructions :
    ∃ f : GComplex.Hom A A,
      (∀ (q : ℤ) x, x ∈ (A).deg 0 q → f.f x = x) ∧ (∀ x, f.f ((A).d x) = (A).d x) ∧
      ∀ (step : Module.End k (GComplex.cone f).V) (n : ℕ),
        (((GComplex.cone f).cutRemainder step) ^ n) (b, 0) ≠ 0 ∧
        (((GComplex.cone f).cutRemainder step) ^ n) (0, b) ≠ 0 :=
  have db := barredDot_closed hT r
  have nb : (A).cls b db ≠ 0 := fun h => extensionClass_ne_zero hT r (Subtype.ext h)
  let ⟨f, h₀, hd, hb, idem, _⟩ := erase_class A b db (tensor_mem_degree (barredDot hT r))
    (boundary_coordinate hT r) nb
  let K := GComplex.cone f
  have left : K.d (b, 0) = 0 := (GComplex.cone_d_apply f b 0).trans
    (by simp only [db, hb, neg_zero, map_zero, add_zero, Prod.mk_zero_zero])
  have right : K.d (0, b) = 0 := (GComplex.cone_d_apply f 0 b).trans
    (by simp only [db, neg_zero, map_zero, add_zero, Prod.mk_zero_zero])
  have bn : b ≠ 0 := fun h => nb (((A).cls_eq_zero_iff_exists _ db).mpr
    ⟨0, (map_zero _).trans h.symm⟩)
  ⟨f, h₀, hd, fun step n =>
    ⟨fun h =>
      let ⟨v, hv⟩ := K.bounds_of_cutRemainder step n _ left h
      nb (((A).cls_eq_zero_iff_exists _ db).mpr
        ⟨-v.1, (map_neg _ _).trans
          (congrArg Prod.fst ((GComplex.cone_d_apply f v.1 v.2).symm.trans hv))⟩),
     fun h =>
      let ⟨v, hv⟩ := K.bounds_of_cutRemainder step n _ right h
      have hit : f.f v.1 + (A).d v.2 = b :=
        congrArg Prod.snd ((GComplex.cone_d_apply f v.1 v.2).symm.trans hv)
      have fixed : f.f (f.f v.1 + (A).d v.2) = f.f v.1 + (A).d v.2 := by
        rw [map_add, idem, hd]
      bn (hit.symm.trans (fixed.symm.trans ((congrArg f.f hit).trans hb)))⟩⟩

end ExoticS4.Spikes.MeridionalReadingKernel
