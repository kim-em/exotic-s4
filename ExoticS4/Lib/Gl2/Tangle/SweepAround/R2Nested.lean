/- The signs of consecutive RII moves in the sweep (MWW Lemma 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Comparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedComparison

/-!
# Consecutive RII moves

In the resolutions of the front diagram, the back insertion of a bigon is the front insertion with
the sign of its half-state. A later insertion preserves the states of the earlier bigons, so the
signs of consecutive insertions multiply to the sign of the combined half-state. The same holds for
removals.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv SweepAround

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- Composites in the coordinates of matched diagrams. -/
theorem Diagram.Match.pullback_comp {X X' Y Y' Z Z' : Diagram P k C} (m : X.Match X')
    (l : Y.Match Y') (q : Z.Match Z') (f : X'.complex.X ⟶ Y'.complex.X)
    (g : Y'.complex.X ⟶ Z'.complex.X) :
    m.pullback l f ≫ l.pullback q g = m.pullback q (f ≫ g) := by
  classical
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  have hl := congrFun₂ ((congrArg Subtype.val
    (Mat_.comp_apply (m.pullback l f) (l.pullback q g) i j)).trans (SupportedCat.sum_val _ _)) σ τ
  have hr := congrFun₂ ((congrArg Subtype.val (Mat_.comp_apply f g (m.index i) (q.index j))).trans
    (map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ :
      (X'.complex.X.X (m.index i) ⟶ Z'.complex.X.X (q.index j)) →+ Matrix _ _ R) _ _))
    (σ ∘ (m.web i).arc.symm) (τ ∘ (q.web j).arc.symm)
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [Matrix.sum_apply, Matrix.sum_apply, ← Equiv.sum_comp l.index]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Equiv.sum_comp ((l.web a).arc.arrowCongr (Equiv.refl Bool)) fun ρ =>
    (f (m.index i) (l.index a)).val (σ ∘ (m.web i).arc.symm) ρ *
      (g (l.index a) (q.index j)).val ρ (τ ∘ (q.web j).arc.symm)

namespace SweepAround
variable {A : Type*} [Category A] [Preadditive A] {V M N : Mat_ A}

private theorem halfTurnbackCount_append {m n : ℕ} (s : Fin m → Bool) (t : Fin n → Bool) :
    halfTurnbackCount (Fin.append s t) = halfTurnbackCount s + halfTurnbackCount t := by
  simp only [halfTurnbackCount, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Consecutive RII insertions (MWW Lemma 3.11, lines 586–601). The second insertion preserves the
state of the first bigons, so the signs multiply. -/
theorem signedEntrance_comp {m n : ℕ} (a : V ⟶ M) (b : M ⟶ N) (s : M.ι → Fin m → Bool)
    (t : N.ι → Fin m → Bool) (u : N.ι → Fin n → Bool) (h : Preserves s t b) :
    signedEntrance a s ≫ signedEntrance b u =
      signedEntrance (a ≫ b) (fun i => Fin.append (t i) (u i)) := by
  funext i l
  simp only [signedEntrance, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : b j l = 0
  · simp only [hz, smul_zero, Limits.comp_zero]
  · rw [h j l hz, halfTurnbackCount_append, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul]
    simp only [riiSign, pow_add]

/-- Consecutive RII removals (MWW Lemma 3.11, lines 586–601). The first removal preserves the state
of the remaining bigons, so the signs multiply. -/
theorem signedExit_comp {m n : ℕ} (a : V ⟶ M) (b : M ⟶ N) (s : V.ι → Fin m → Bool)
    (t : V.ι → Fin n → Bool) (u : M.ι → Fin n → Bool) (h : Preserves t u a) :
    signedExit a s ≫ signedExit b u = signedExit (a ≫ b) (fun i => Fin.append (s i) (t i)) := by
  funext i l
  simp only [signedExit, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : a i j = 0
  · simp only [hz, smul_zero, Limits.zero_comp]
  · rw [← h i j hz, halfTurnbackCount_append, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul]
    simp only [riiSign, pow_add]

section Bigon
open Diagram ReidemeisterDiagram ReidemeisterThree FoamCat.RII.Parallel
variable {D : Type} {H H' : DiagramContext P k Bool D}

/-- The half-state of one bigon records whether both crossings are turnbacks. -/
def bigonHalf (H : DiagramContext P k Bool D)
    (i : (FoamCat.forgetDegree.mapMat_.obj (H.plug (parallelBigon (P := P) (k := k))).complex.X).ι)
    (_ : Fin 1) : Bool := decide (bigonState H i = (false, true))

omit [Invertible (2 : R)] in
private theorem sign_eq (p : Bool × Bool) : (turnbackSign p : R) =
    ((riiSign (halfTurnbackCount fun _ : Fin 1 => decide (p = (false, true))) : ℤ) : R) := by
  by_cases h : p = (false, true) <;> simp [turnbackSign, halfTurnbackCount, riiSign, h]

private theorem comp_arc {E E' : Type} (e : E ≃ E') (σ : E → Bool) : (σ ∘ e.symm) ∘ e = σ :=
  funext fun x => congrArg σ (e.symm_apply_apply x)

omit [Invertible (2 : R)] in
private theorem solve_sign (p : Bool × Bool) {x y : R} (h : x = turnbackSign p * y) :
    y = (riiSign (halfTurnbackCount fun _ : Fin 1 => decide (p = (false, true))) : ℤ) • x := by
  rw [zsmul_eq_mul, ← sign_eq, h, ← mul_assoc]
  unfold turnbackSign
  split_ifs <;> ring

/-- The back insertion of a bigon in the resolutions of the front diagram (MWW Lemma 3.11). -/
theorem back_insertion (h : H.Match H') :
    (h.plug (r2Strands (P := P) (k := k)).mirrorMatch).pullback (h.plug parallelBigon.mirrorMatch)
        (H'.map backBigonEquiv.inv).f =
      signedEntrance (FoamCat.forgetDegree.mapMat_.map
        (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f)
        (bigonHalf H) := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  have e := placed_insertion (P := P) (k := k) h i j
    (σ ∘ ((h.plug r2Strands.mirrorMatch).web i).arc.symm)
    (τ ∘ ((h.plug parallelBigon.mirrorMatch).web j).arc.symm)
  exact solve_sign (bigonState H j)
    ((congrArg₂ ((H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon)
      bigonEquiv.inv).f i j).val (comp_arc _ σ) (comp_arc _ τ)).symm.trans e)

/-- The back removal of a bigon in the resolutions of the front diagram (MWW Lemma 3.11). -/
theorem back_removal (h : H.Match H') :
    (h.plug (parallelBigon (P := P) (k := k)).mirrorMatch).pullback (h.plug r2Strands.mirrorMatch)
        (H'.map backBigonEquiv.hom).f =
      signedExit (FoamCat.forgetDegree.mapMat_.map
        (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f)
        (bigonHalf H) := by
  funext i j
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  have e := placed_removal (P := P) (k := k) h i j
    (σ ∘ ((h.plug parallelBigon.mirrorMatch).web i).arc.symm)
    (τ ∘ ((h.plug r2Strands.mirrorMatch).web j).arc.symm)
  exact solve_sign (bigonState H i)
    ((congrArg₂ ((H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands)
      bigonEquiv.hom).f i j).val (comp_arc _ σ) (comp_arc _ τ)).symm.trans e)

end Bigon

end SweepAround
end ExoticS4.Gl2.Tangle
