module

public import ExoticS4.Lib.Homological.DGCat.BankDifferential
public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidHom
public import ExoticS4.Lib.Gl2.Tangle.Quantum

/-!
# Recutting an open disk bar at a common middle complex

F 1346–1359, 2564–2574. A middle comparison acts on the two adjacent
banks in opposite directions. Its homotopy inverse need only be inverse up
to homotopy. The recut primitive uses one suspended comparison letter and
one length-zero correction. Nonclosed exterior coupons retain their
internal differentials.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
  {a b : C.Obj} (e : (C.Hom a b).V) (v : (C.Hom b a).V) (h : (C.Hom a a).V)

/-- Insert the common recut and its reverse on the neighbouring banks.
The inverse homotopy contributes the length-zero term with the parity of the
outer right-module input (F 203–217, 563–575, 2567–2571). -/
def recutPrimitive (m : (M.obj a).V) (x : (L.obj a).V) : (barTensor M L).V :=
  crossingWord M L (M.actR b a m v) e x +
    (barPair M L a).f (M.actR a a ((M.obj a).sgn m) h ⊗ₜ[k] x)

private theorem pair_d (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V) :
    (barTensor M L).d ((barPair M L a).f (m ⊗ₜ[k] x)) =
      (barPair M L a).f ((M.obj a).d m ⊗ₜ[k] x) +
      (barPair M L a).f ((M.obj a).sgn m ⊗ₜ[k] (L.obj a).d x) :=
  by rw [← (barPair M L a).comm_apply, GComplex.tensor_d_tmul, map_add]

/-- Homotopy equation on arbitrary open-bank coupons. Only the homotopy
at the old middle object occurs in this direction (F 563–575, 2567–2571).
Reversing the comparison uses its other inverse homotopy. -/
theorem recutPrimitive_d (de : (C.Hom a b).d e = 0) (dv : (C.Hom b a).d v = 0)
    (se : (C.Hom a b).sgn e = e) (sv : (C.Hom b a).sgn v = v)
    (sh : (C.Hom a a).sgn h = -h) (dh : (C.Hom a a).d h = C.compL a b a v e - C.id a)
    (m : (M.obj a).V) (x : (L.obj a).V) :
    (barTensor M L).d (recutPrimitive M L e v h m x) +
        recutPrimitive M L e v h ((M.obj a).d m) x +
        recutPrimitive M L e v h ((M.obj a).sgn m) ((L.obj a).d x) =
      (barPair M L b).f (M.actR b a m v ⊗ₜ[k] L.actL a b e x) -
        (barPair M L a).f (m ⊗ₜ[k] x) := by
  simp only [recutPrimitive, map_add, crossingWord_d, pair_d, M.d_actR, M.sgn_actR,
    de, dv, se, sv, sh, dh, GComplex.d_sgn, GComplex.sgn_sgn, map_sub, map_neg,
    LinearMap.neg_apply, map_zero, add_zero, M.actR_actR, M.actR_id, add_tmul, sub_tmul,
    neg_tmul, map_add, map_sub, map_neg]
  simp only [crossingWord, map_zero, LinearMap.zero_apply, sub_zero]
  abel

end ExoticS4.DGCat

namespace ExoticS4.Gl2.Tangle

open CategoryTheory DGCat FoamCat TensorProduct

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {P : Pigments R} {B I : Type}
  (F : I → Diagram P k B) {i j : I}

local notation "𝒟" => dgCatOn (fun t => Diagram.complex (F t))

/-- Any presented middle braid reduction induces a simultaneous recut
of both adjacent disk actions. The same primitive works for all coupons,
including nonclosed inputs (F 1346–1359, 2564–2574). -/
theorem BraidReduction.recut_banks (r : BraidReduction (F i) (F j)) (M : (𝒟).RightModule)
    (L : (𝒟).LeftModule) :
    let e : ((𝒟).Hom i j).V := matrixIncl _ _ r.equiv.hom.f
    let v : ((𝒟).Hom j i).V := matrixIncl _ _ r.equiv.inv.f
    ∃ h : ((𝒟).Hom i i).V, ∀ (m : (M.obj i).V) (x : (L.obj i).V),
      (barTensor M L).d (recutPrimitive M L e v h m x) +
        recutPrimitive M L e v h ((M.obj i).d m) x +
        recutPrimitive M L e v h ((M.obj i).sgn m) ((L.obj i).d x) =
      (barPair M L j).f (M.actR j i m v ⊗ₜ[k] L.actL i j e x) -
        (barPair M L i).f (m ⊗ₜ[k] x) := by
  obtain ⟨H, hH, dH⟩ := (Cx.homotopic_iff_boundary (k := k) _ _).mp r.equiv.hom_inv
  refine ⟨matrixIncl _ _ H, fun m x => recutPrimitive_d M L _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ m x⟩
  · exact (matrixIncl_d _ _ _).trans
      ((congrArg (matrixIncl _ _) r.equiv.hom.closed).trans (map_zero _))
  · exact (matrixIncl_d _ _ _).trans
      ((congrArg (matrixIncl _ _) r.equiv.inv.closed).trans (map_zero _))
  · simpa using ((𝒟).Hom i j).sgn_deg 0 0 _ (matrixIncl_homog _ _ _ _ r.equiv.hom.deg)
  · simpa using ((𝒟).Hom j i).sgn_deg 0 0 _ (matrixIncl_homog _ _ _ _ r.equiv.inv.deg)
  · simpa using ((𝒟).Hom i i).sgn_deg (-1) 0 _ (matrixIncl_homog _ _ _ _ hH)
  · refine (matrixIncl_d _ _ H).trans
      ((congrArg (matrixIncl _ _) dH).trans ((map_sub _ _ _).trans ?_))
    apply congrArg₂ (· - ·) _ rfl
    exact ((TensorProduct.lift.tmul _ _).trans (matrixIncl_comp _ _ _ _ _)).symm

end ExoticS4.Gl2.Tangle
