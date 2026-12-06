module

public import ExoticS4.Lib.Annular.RadialWire

/-!
# The affine Weyl equation on the reconstructed wire

After reconstruction, a flag matrix has lower-left entry divisible by the
wire parameter. This permits exchange of the two lattices over the original
power series ring, over all coefficient algebras (X 4746–4794).
-/

public noncomputable section

open CategoryTheory Matrix PowerSeries

namespace ExoticS4.Annular

variable {A : Type} [CommRing A]

/-- The upper-right entry after the change of flag. The factor of the
wire parameter is removed coefficient by coefficient (X 4755–4762). -/
private def unscale (c : Aˣ) (z : A⟦X⟧) : A⟦X⟧ :=
  C (↑c⁻¹ : A) * mk (fun n => coeff (n + 1) z)

private theorem unscale_mul (c : Aˣ) (z : A⟦X⟧) (hz : constantCoeff z = 0) :
    unscale c z * (C (c : A) * X) = z :=
  calc
    _ = C ((↑c⁻¹ : A) * (c : A)) * (mk (fun n => coeff (n + 1) z) * X) := by
      rw [map_mul, unscale]; ring
    _ = z := by simpa [hz] using z.eq_shift_mul_X_add_const.symm

/-- Entries of the pole-cleared change of flag at Weyl scalar `c` (X 4755–4762). -/
def reflectedMatrix (c : Aˣ) (M : Matrix (Fin 2) (Fin 2) A⟦X⟧) :
    Matrix (Fin 2) (Fin 2) A⟦X⟧ :=
  !![M 1 1, unscale c (M 1 0); C (c : A) * X * M 0 1, M 0 0]

/-- Reflection commutes with every coefficient change, including specialization
to an infinitesimal test algebra (X 4755–4794). -/
theorem reflectedMatrix_map {B : Type} [CommRing B] (f : A →+* B) (c : Aˣ)
    (M : Matrix (Fin 2) (Fin 2) A⟦X⟧) :
    (reflectedMatrix c M).map (PowerSeries.map f) =
      reflectedMatrix (Units.map f.toMonoidHom c) (M.map (PowerSeries.map f)) := by
  ext i j n
  fin_cases i <;> fin_cases j <;>
    simp [reflectedMatrix, unscale, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]

theorem reflectedMatrix_intertwines (c : Aˣ) (M : Matrix (Fin 2) (Fin 2) A⟦X⟧)
    (h : constantCoeff (M 1 0) = 0) :
    affineWeyl c * M = reflectedMatrix c M * affineWeyl c := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [affineWeyl, reflectedMatrix, Matrix.mul_apply, Fin.sum_univ_two, unscale_mul c _ h,
      mul_comm (M 0 0)]

/-- The change of flag respects composition of wire actions (X 4746–4762). -/
theorem reflectedMatrix_mul (c : Aˣ) (M N : Matrix (Fin 2) (Fin 2) A⟦X⟧)
    (hM : constantCoeff (M 1 0) = 0) (hN : constantCoeff (N 1 0) = 0) :
    reflectedMatrix c (M * N) = reflectedMatrix c M * reflectedMatrix c N := by
  have hMN : constantCoeff ((M * N) 1 0) = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  apply mul_affineWeyl_injective c
  change reflectedMatrix c (M * N) * affineWeyl c = _ * affineWeyl c
  rw [← reflectedMatrix_intertwines c _ hMN, ← Matrix.mul_assoc,
    reflectedMatrix_intertwines c M hM, Matrix.mul_assoc, reflectedMatrix_intertwines c N hN,
    ← Matrix.mul_assoc]

theorem reflectedMatrix_det (c : Aˣ) (M : Matrix (Fin 2) (Fin 2) A⟦X⟧)
    (h : constantCoeff (M 1 0) = 0) : (reflectedMatrix c M).det = M.det := by
  rw [Matrix.det_fin_two]
  change M 1 1 * M 0 0 - unscale c (M 1 0) * (C (c : A) * X * M 0 1) = M.det
  rw [← mul_assoc (unscale _ _) _ _, unscale_mul c _ h, Matrix.det_fin_two]
  ring

private theorem reflected_lower (c : Aˣ) (M : Matrix (Fin 2) (Fin 2) A⟦X⟧) :
    constantCoeff (reflectedMatrix c M 1 0) = 0 := by simp [reflectedMatrix]

theorem reflectedMatrix_twice (c : Aˣ) (M : Matrix (Fin 2) (Fin 2) A⟦X⟧)
    (h : constantCoeff (M 1 0) = 0) : reflectedMatrix c (reflectedMatrix c M) = M := by
  apply mul_affineWeyl_injective c
  apply mul_affineWeyl_injective c
  change (reflectedMatrix c (reflectedMatrix c M) * affineWeyl c) * affineWeyl c =
    (M * affineWeyl c) * affineWeyl c
  rw [← reflectedMatrix_intertwines c _ (reflected_lower c M), Matrix.mul_assoc,
    ← reflectedMatrix_intertwines c M h, ← Matrix.mul_assoc, affineWeyl_sq, Matrix.mul_assoc,
    affineWeyl_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {H : AugmentedHeart C one positive} (W : HeartReconstruction H) (c : kˣ)
  (Aₖ : CommAlgCat k)

private abbrev scalarAt := Units.map (algebraMap k Aₖ).toMonoidHom c

private def reflectedArc (x : W.Flag Aₖ) : (ArcGroup.Jg k).obj Aₖ :=
  let g := W.nu.hom.app Aₖ x.val
  let M := reflectedMatrix (scalarAt c Aₖ) g.val.val
  let hd := reflectedMatrix_det (scalarAt c Aₖ) g.val.val x.property
  let g' := GeneralLinearGroup.mk'' M (hd.symm ▸ (GeneralLinearGroup.det g.val).isUnit)
  ⟨g', ArcGroup.mem_constDetSubgroup.mpr <|
    (ArcGroup.mem_constDetSubgroup.mp g.property).imp fun _ ha => ha.trans hd.symm⟩

private theorem nu_inv_apply (g : (ArcGroup.Jg k).obj Aₖ) :
    W.nu.hom.app Aₖ (W.nu.inv.app Aₖ g) = g :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.inv_hom_id_app Aₖ)) g

/-- Transport the reflected matrix back to the reconstructed flag over the same
coefficient algebra (X 4755–4762). -/
def reflectFlag (x : W.Flag Aₖ) : W.Flag Aₖ :=
  ⟨W.nu.inv.app Aₖ (reflectedArc W c Aₖ x), by
    rw [nu_inv_apply]; exact reflected_lower _ _⟩

theorem reflectFlag_read (x : W.Flag Aₖ) :
    (W.nu.hom.app Aₖ (reflectFlag W c Aₖ x).val).val.val =
      reflectedMatrix (Units.map (algebraMap k Aₖ).toMonoidHom c) (W.nu.hom.app Aₖ x.val).val.val :=
  congrArg (fun g : (ArcGroup.Jg k).obj Aₖ => g.val.val) (nu_inv_apply W Aₖ _)

private theorem flag_ext {x y : W.Flag Aₖ}
    (h : (W.nu.hom.app Aₖ x.val).val.val = (W.nu.hom.app Aₖ y.val).val.val) : x = y :=
  Subtype.ext ((W.nu.app Aₖ).groupIsoToMulEquiv.injective (Subtype.ext (Units.ext h)))

theorem reflectFlag_involutive : Function.Involutive (reflectFlag W c Aₖ) := fun x =>
  flag_ext W Aₖ ((reflectFlag_read W c Aₖ _).trans
    ((congrArg (reflectedMatrix _) (reflectFlag_read W c Aₖ x)).trans
      (reflectedMatrix_twice _ _ x.property)))

/-- Once the moving wire is reconstructed and the scalar is specified, the flag
equivalence and its pole-cleared equation have an explicit solution over every
coefficient algebra. Identifying a physical radial crossing with this solution
requires its intertwining equation (X 4755–4794). -/
def radialWireOfScalar : RadialWireComparison W where
  weylConst := c
  reflection A := (reflectFlag_involutive W c A).toPerm (reflectFlag W c A)
  intertwines A x := (reflectedMatrix_intertwines _ _ x.property).trans
    (congrArg (· * affineWeyl _) (reflectFlag_read W c A x).symm)

/-- The equation with an independently specified second flag determines its
entire series matrix, including over nonreduced rings. -/
theorem eq_reflectFlag_iff (x y : W.Flag Aₖ) :
    y = reflectFlag W c Aₖ x ↔
      affineWeyl (Units.map (algebraMap k Aₖ).toMonoidHom c) * (W.nu.hom.app Aₖ x.val).val.val =
        (W.nu.hom.app Aₖ y.val).val.val * affineWeyl (Units.map (algebraMap k Aₖ).toMonoidHom c) :=
  ⟨fun e => e ▸ (radialWireOfScalar W c).intertwines Aₖ x, fun eqn =>
    flag_ext W Aₖ (mul_affineWeyl_injective _ (eqn.symm.trans
      ((radialWireOfScalar W c).intertwines Aₖ x)))⟩

/-- Each independent geometric radial comparison with this Weyl scalar
recovers the same automorphism of the whole flag (X 4755–4794). -/
theorem RadialWireComparison.reflection_eq (R : RadialWireComparison W) (x : W.Flag Aₖ) :
    R.reflection Aₖ x = reflectFlag W R.weylConst Aₖ x :=
  (eq_reflectFlag_iff W R.weylConst Aₖ x _).2 (R.intertwines Aₖ x)

end ExoticS4.Annular
