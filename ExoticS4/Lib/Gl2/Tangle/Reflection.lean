/-
Reflection of foam matrices for the local R3 Gaussian pivots (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# Reflection of degree-zero foam cylinders

Reversing a foam transposes its colouring matrix and preserves its intrinsic degree.
For equal quantum shifts this gives the reverse degree-zero arrow, used to invert
concrete R3 differential components after delooping (F l.1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Reflection preserves the generated foam lattice and its intrinsic degree. -/
theorem IsFoam.transpose {C E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {W : Web C E} {V : Web C F} {d : ℤ}
    {M : Matrix (E → Bool) (F → Bool) R} (h : IsFoam P k W V d M) :
    IsFoam P k V W d M.transpose := by
  induction h with
  | zero W V d => simpa only [Matrix.transpose_zero] using IsFoam.zero V W d
  | add _ _ hf hg => simpa only [Matrix.transpose_add] using hf.add hg
  | smul a _ hf => simpa only [Matrix.transpose_smul] using hf.smul a
  | id W => simpa only [Web.proj, Matrix.diagonal_transpose] using IsFoam.id W
  | comp _ _ hf hg => simpa only [Matrix.transpose_mul, add_comm] using hg.comp hf
  | dot W p => simpa only [Web.dotMat, Matrix.diagonal_transpose] using IsFoam.dot W p
  | saddle W a b hab =>
      rw [show (W.saddleMat P a b).transpose = W.saddleMat P a b from
        Matrix.diagonal_transpose _, ← Web.surgery_saddleMat P W a b]
      simpa only [Web.surgery_surgery] using
        IsFoam.saddle (P := P) (k := k) (W.surgery a b) a b hab
  | birth W => exact IsFoam.death W
  | death W => exact IsFoam.birth W
  | relabel W e =>
      simpa only [Web.transpose_relabelMat, Web.relabel_relabel_symm] using
        IsFoam.relabel (P := P) (k := k) (W.relabel e) e.symm
  | reindex f h hf =>
      rw [h.supported.reindex_proj_mul f, Matrix.transpose_mul]
      simpa only [Web.proj, Matrix.diagonal_transpose] using hf.reindex f
  | reglue θ _ hf => exact hf.reglue θ
  | tmul _ _ hf hg => exact hf.tmul hg

namespace FoamCat

/-- Reverse a foam between equal quantum shifts. Its intrinsic degree is zero. -/
def reverseCylinder {C : Type} {X Y : FoamCat P k C} (h : X.shift = Y.shift)
    (f : X ⟶ Y) : Y ⟶ X :=
  homMk f.val.transpose (f.property.transpose.of_eq (by simp only [h, sub_self]))

/-- The reverse cylinder has the transposed colouring matrix. -/
theorem reverseCylinder_val {C : Type} {X Y : FoamCat P k C} (h : X.shift = Y.shift)
    (f : X ⟶ Y) : (reverseCylinder h f).val = f.val.transpose := rfl

end FoamCat

end ExoticS4.Gl2.Tangle
