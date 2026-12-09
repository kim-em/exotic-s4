module

public import ExoticS4.Lib.Annular.Heart

/-!
# The radial flag on the moving wire

The two radial placements compare projective matrices in winding zero. On the
wire the pole-cleared intertwiner equals the affine Weyl matrix. Conjugation by
this matrix gives its determinant-preserving lift on flag matrices (X lines
4641–4662, 4746–4794).
-/

@[expose] public noncomputable section

open CategoryTheory Matrix PowerSeries

namespace ExoticS4.Annular

variable {k : Type} [Field k]
variable {C : DGCat k} {one positive : C.Obj}
variable {H : AugmentedHeart C one positive}

/-- The radial flag is the upper constant line in the positive placement. -/
def HeartReconstruction.Flag (W : HeartReconstruction H) (A : CommAlgCat k) :=
  {x : W.Pi.obj A // constantCoeff ((W.nu.hom.app A x).val.val 1 0) = 0}

/-- The affine Weyl matrix in the ordered wire basis. -/
def affineWeyl {A : Type} [CommRing A] (c : Aˣ) : Matrix (Fin 2) (Fin 2) (PowerSeries A) :=
  !![0, 1; PowerSeries.C (c : A) * PowerSeries.X, 0]

private theorem wireRoot_upper {A : Type} [CommRing A] (n : ℕ) (a : A) :
    (wireRoot (i := 0) (j := 1) (by decide) n a).val.val =
      !![1, PowerSeries.C a * X ^ n; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wireRoot, Matrix.transvection]

private theorem wireRoot_lower {A : Type} [CommRing A] (n : ℕ) (a : A) :
    (wireRoot (i := 1) (j := 0) (by decide) n a).val.val =
      !![1, 0; PowerSeries.C a * X ^ n, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wireRoot, Matrix.transvection]

/-- The affine Weyl equation sends an upper jet of order (n) to a lower
jet of order (n+1), including over nonreduced coefficient algebras. -/
theorem affineWeyl_wireRoot {A : Type} [CommRing A] (c : Aˣ) (a : A) (n : ℕ) :
    affineWeyl c * (wireRoot (i := 0) (j := 1) (by decide) n a).val.val =
      (wireRoot (i := 1) (j := 0) (by decide) (n + 1) ((c : A) * a)).val.val * affineWeyl c := by
  have h : PowerSeries.C (c : A) * X * (PowerSeries.C a * X ^ n) =
      PowerSeries.C ((c : A) * a) * X ^ (n + 1) := by
    rw [map_mul]
    ring
  rw [wireRoot_upper, wireRoot_lower]
  simp [affineWeyl, h]

/-- The square of the pole-cleared Weyl matrix is central (X 4755–4762). -/
theorem affineWeyl_sq {A : Type} [CommRing A] (c : Aˣ) :
    affineWeyl c * affineWeyl c =
      (PowerSeries.C (c : A) * X) • (1 : Matrix (Fin 2) (Fin 2) (PowerSeries A)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineWeyl]

/-- Clearing the pole in the Weyl equation retains uniqueness over any coefficient algebra. -/
theorem mul_affineWeyl_injective {A : Type} [CommRing A] (c : Aˣ) :
    Function.Injective (· * affineWeyl c) := by
  intro M N h
  have scaled := congrArg (fun m => m * affineWeyl c) h
  simp only [Matrix.mul_assoc, affineWeyl_sq, Matrix.mul_smul, Matrix.mul_one] at scaled
  exact Matrix.ext fun i j => PowerSeries.X_mul_cancel
    ((c.isUnit.map PowerSeries.C).mul_left_cancel
      (by simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
        using congrFun (congrFun scaled i) j))

/-- The two placements on the scalar-degree-zero wire give the pole-cleared equation
on the determinant-preserving lift of each flag point. -/
structure RadialWireComparison (W : HeartReconstruction H) where
  /-- The nonzero scalar of the crossing comparison. -/
  weylConst : kˣ
  /-- The lifted comparison of the two flag representations. -/
  reflection : ∀ A, W.Flag A ≃ W.Flag A
  /-- Equation of the two actions on the balanced wire, after clearing the pole. -/
  intertwines : ∀ (A : CommAlgCat k) (x : W.Flag A),
    affineWeyl (Units.map (algebraMap k A |>.toMonoidHom) weylConst) *
        (W.nu.hom.app A x.val).val.val =
      (W.nu.hom.app A (reflection A x).val).val.val *
        affineWeyl (Units.map (algebraMap k A |>.toMonoidHom) weylConst)

namespace RadialWireComparison

variable {W : HeartReconstruction H} (R : RadialWireComparison W)

/-- The based first jet preserves the positive radial flag. -/
def upperFlagJet (W : HeartReconstruction H) : W.Flag (wireDual k) :=
  ⟨W.upperJet, by rw [W.upperJet_read]; simp [upperWireJet, wireRoot_upper]⟩

/-- The same dual-number point evaluates to the lower order-two root jet in the
reflected placement (X lines 4755–4794). -/
theorem reflectedUpperJet_read :
    W.nu.hom.app (wireDual k) (R.reflection (wireDual k) (upperFlagJet W)).val =
      lowerWireJet k R.weylConst := by
  let c := Units.map (algebraMap k (wireDual k) |>.toMonoidHom) R.weylConst
  refine Subtype.ext (Units.ext (mul_affineWeyl_injective c ?_))
  change (W.nu.hom.app (wireDual k) (R.reflection (wireDual k) (upperFlagJet W)).val).val.val *
    affineWeyl c = (lowerWireJet k R.weylConst).val.val * affineWeyl c
  rw [← R.intertwines (wireDual k) (upperFlagJet W)]
  change affineWeyl c * (W.nu.hom.app (wireDual k) W.upperJet).val.val = _
  rw [W.upperJet_read]
  have hparam : (c : DualNumber k) * TrivSqZeroExt.inr (1 : k) =
      TrivSqZeroExt.inr (R.weylConst : k) := by
    change TrivSqZeroExt.inl (R.weylConst : k) * TrivSqZeroExt.inr (1 : k) = _
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  change affineWeyl c *
      (wireRoot (i := 0) (j := 1) (by decide) 1 (TrivSqZeroExt.inr (1 : k))).val.val =
    (wireRoot (i := 1) (j := 0) (by decide) 2 (TrivSqZeroExt.inr (R.weylConst : k))).val.val *
      affineWeyl c
  rw [← hparam]
  exact affineWeyl_wireRoot c (TrivSqZeroExt.inr (1 : k)) 1

end RadialWireComparison

end ExoticS4.Annular
