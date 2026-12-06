/- Opposite complexes and scalar-free duality (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Contravariant additive functors on finite complexes

The dual has degrees `-h` and transposed differential. We use the unsigned
opposite-complex convention; with this convention the transposed homotopy also
has degree -1. No degree-dependent sign is added to a degree-zero chain map.
This is a construction on complexes, not a geometric mirror theorem.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory Opposite
variable {A B : Type*} [Category A] [Preadditive A] [Category B] [Preadditive B]
  (F : Aᵒᵖ ⥤ B) [F.Additive]

/-- Apply a contravariant functor to each member of a finite family. -/
def dualX (M : Mat_ A) : Mat_ B := ⟨M.ι, fun i => F.obj (op (M.X i))⟩

/-- Apply the functor to the transpose of a matrix. -/
def dualMatrix {M N : Mat_ A} (f : M ⟶ N) : dualX F N ⟶ dualX F M :=
  fun i j => F.map (f j i).op

@[simp] theorem dualMatrix_zero (M N : Mat_ A) :
    dualMatrix F (0 : M ⟶ N) = 0 := by
  exact funext fun _ => funext fun _ => F.map_zero _ _

@[simp] theorem dualMatrix_add {M N : Mat_ A} (f g : M ⟶ N) :
    dualMatrix F (f + g) = dualMatrix F f + dualMatrix F g :=
  funext fun _ => funext fun _ => F.map_add

@[simp] theorem dualMatrix_comp {M N K : Mat_ A} (f : M ⟶ N) (g : N ⟶ K) :
    dualMatrix F (f ≫ g) = dualMatrix F g ≫ dualMatrix F f := by
  exact Mat_.hom_ext _ _ fun i j =>
    show F.map (∑ t, f j t ≫ g t i).op =
      ∑ t, F.map (g t i).op ≫ F.map (f j t).op from by
      simp only [op_sum, op_comp, F.map_sum, F.map_comp]

open scoped Classical in
@[simp] theorem dualMatrix_id (M : Mat_ A) :
    dualMatrix F (𝟙 M) = 𝟙 (dualX F M) := by
  exact funext fun (i : M.ι) => funext fun (j : M.ι) => if h : i = j then by
    subst j
    exact (congrArg (fun t : M.X i ⟶ M.X i => F.map t.op)
      (Mat_.id_apply_self M i)).trans
        ((F.map_id _).trans (Mat_.id_apply_self (dualX F M) i).symm)
  else (congrArg (fun t : M.X j ⟶ M.X i => F.map t.op)
    (Mat_.id_apply_of_ne M j i (Ne.symm h))).trans
      ((F.map_zero _ _).trans (Mat_.id_apply_of_ne (dualX F M) i j h).symm)

/-- Negating both endpoint degrees after transposition preserves arrow degree. -/
theorem dual_degree (a b n : ℤ) (h : b = a + n) : -a = -b + n := by omega

/-- A homogeneous matrix stays homogeneous in the opposite complex. -/
theorem isHomog_dual {M N : Mat_ A} {dM : M.ι → ℤ} {dN : N.ι → ℤ} {n : ℤ}
    {f : M ⟶ N} (hf : IsHomog dM dN n f) :
    IsHomog (M := dualX F N) (N := dualX F M) (fun i => -dN i) (fun i => -dM i)
      n (dualMatrix F f) :=
  fun i j h => dual_degree _ _ _ (hf j i (fun hz =>
    h ((congrArg (fun t : M.X j ⟶ N.X i => F.map t.op) hz).trans (F.map_zero _ _))))

/-- Unsigned opposite complex: homological degree is negated. -/
def dual (K : Cx A) : Cx B where
  X := dualX F K.X
  deg i := -K.deg i
  d := dualMatrix F K.d
  d_deg := isHomog_dual F K.d_deg
  d_comp_d := (dualMatrix_comp F K.d K.d).symm.trans
    ((congrArg (dualMatrix F) K.d_comp_d).trans (dualMatrix_zero F _ _))

/-- Degree-zero chain maps dualize with no extra sign. -/
def dualHom {K L : Cx A} (φ : K ⟶ L) : dual F L ⟶ dual F K where
  f := dualMatrix F φ.f
  deg := isHomog_dual F φ.deg
  comm := (dualMatrix_comp F φ.f L.d).symm.trans
    ((congrArg (dualMatrix F) φ.comm.symm).trans (dualMatrix_comp F K.d φ.f))

@[simp] theorem dualHom_id (K : Cx A) : dualHom F (𝟙 K) = 𝟙 (dual F K) :=
  Hom.ext (dualMatrix_id F K.X)

@[simp] theorem dualHom_comp {K L N : Cx A} (φ : K ⟶ L) (ψ : L ⟶ N) :
    dualHom F (φ ≫ ψ) = dualHom F ψ ≫ dualHom F φ :=
  Hom.ext (dualMatrix_comp F φ.f ψ.f)

/-- Duality preserves homotopies, reversing their source and target. -/
def Homotopy.dual {K L : Cx A} {φ ψ : K ⟶ L} (h : Homotopy φ ψ) :
    Homotopy (dualHom F φ) (dualHom F ψ) where
  h := dualMatrix F h.h
  deg := isHomog_dual F h.deg
  eq := by
    simpa only [dualHom, Cx.dual, dualMatrix_add, dualMatrix_comp, add_comm]
      using congrArg (dualMatrix F) h.eq

/-- A comparison has exactly the same scalar after dualizing. -/
theorem Homotopic.dual {K L : Cx A} {φ ψ : K ⟶ L} (h : Homotopic φ ψ) :
    Homotopic (dualHom F φ) (dualHom F ψ) := Nonempty.map (Homotopy.dual F) h

/-- Dualize the specified equivalence, rather than choosing a new inverse. -/
def HEquiv.dual {K L : Cx A} (e : HEquiv K L) : HEquiv (dual F L) (dual F K) where
  hom := dualHom F e.hom
  inv := dualHom F e.inv
  hom_inv := by simpa only [dualHom_comp, dualHom_id] using e.inv_hom.dual F
  inv_hom := by simpa only [dualHom_comp, dualHom_id] using e.hom_inv.dual F

end ExoticS4.Gl2.Tangle.Cx
