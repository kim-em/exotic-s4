/- RII moves separated by a change of cuts (MWW Lemma 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Nested

/-!
# RII moves separated by a change of cuts

After the insertion of some bigons the diagram is cut again, so that the next two strands fill the
hole of a new exterior. A change of cuts permutes the resolutions. The earlier crossings lie in the
new exterior, so the next insertion preserves their resolutions, and the signs multiply. The
removals are treated in the same way, in the opposite order.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool Diagram ReidemeisterDiagram ReidemeisterThree

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- A change of cuts preserves every label of the resolutions. -/
theorem preserves_recut {C S : Type} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L)
    {s : K.X.ι → S} {t : L.X.ι → S} (h : ∀ i, s i = t (r.vertex i)) :
    Preserves s t r.matrix := by
  intro i j hij
  by_cases e : r.vertex i = j
  · exact (h i).trans (congrArg t e)
  · exact (hij (by simp [CubeRecut.matrix, e])).elim

/-- Consecutive insertions separated by a map preserving the states of the first bigons. -/
theorem signedEntrance_comp_comp {A : Type*} [Category A] [Preadditive A] {V M M' N : Mat_ A}
    {m n : ℕ} (a : V ⟶ M) (c : M ⟶ M') (b : M' ⟶ N) (s : M.ι → Fin m → Bool)
    (s' : M'.ι → Fin m → Bool) (t : N.ι → Fin m → Bool) (u : N.ι → Fin n → Bool)
    (hc : Preserves s s' c) (hb : Preserves s' t b) :
    signedEntrance a s ≫ c ≫ signedEntrance b u =
      signedEntrance (a ≫ c ≫ b) (fun i => Fin.append (t i) (u i)) := by
  have h : c ≫ signedEntrance b u = signedEntrance (c ≫ b) u := by
    funext i j
    simp only [signedEntrance, Mat_.comp_apply, Finset.smul_sum, Preadditive.comp_zsmul]
  rw [h]
  exact signedEntrance_comp a (c ≫ b) s t u (hc.comp hb)

/-- Consecutive removals separated by a map preserving the states of the remaining bigons. -/
theorem signedExit_comp_comp {A : Type*} [Category A] [Preadditive A] {V M M' N : Mat_ A}
    {m n : ℕ} (a : V ⟶ M) (c : M ⟶ M') (b : M' ⟶ N) (s : V.ι → Fin m → Bool)
    (t : V.ι → Fin n → Bool) (u : M.ι → Fin n → Bool) (u' : M'.ι → Fin n → Bool)
    (ha : Preserves t u a) (hc : Preserves u u' c) :
    signedExit a s ≫ c ≫ signedExit b u' =
      signedExit (a ≫ c ≫ b) (fun i => Fin.append (s i) (t i)) := by
  have h : signedExit a s ≫ c = signedExit (a ≫ c) s := by
    funext i j
    simp only [signedExit, Mat_.comp_apply, Finset.smul_sum, Preadditive.zsmul_comp]
  rw [← Category.assoc, h, signedExit_comp (a ≫ c) b s t u' (ha.comp hc), Category.assoc]

variable {D : Type}

/-- **MWW Lemma 3.11** (lines 586–601), the inductive step for insertions. The map `f'` inserts the
first bigons of the back diagram, with the sign of their half-state `s`. The changes of cuts `r` and
`r'` agree at matched resolutions, and the new exterior records `s`. Then the insertion of one more
bigon multiplies the signs. -/
theorem back_insertion_step {m : ℕ} {X X' Y Y' : Diagram P k D} {H H' : DiagramContext P k Bool D}
    (x : X.Match X') (y : Y.Match Y') (h : H.Match H')
    (f : X.complex.X ⟶ Y.complex.X) (f' : X'.complex.X ⟶ Y'.complex.X)
    (s : Y.complex.X.ι → Fin m → Bool)
    (hf : x.pullback y f' = signedEntrance (FoamCat.forgetDegree.mapMat_.map f) s)
    (r : CubeRecut Y.complex (H.plug r2Strands).complex)
    (r' : CubeRecut Y'.complex (H'.plug r2Strands.mirror).complex)
    (hr : y.pullback (h.plug r2Strands.mirrorMatch) r'.matrix =
      FoamCat.forgetDegree.mapMat_.map r.matrix)
    (v : H.SpectatorState → Fin m → Bool)
    (hv : ∀ i, s i = v (H.spectatorState r2Strands (r.vertex i))) :
    x.pullback (h.plug parallelBigon.mirrorMatch)
        (f' ≫ r'.matrix ≫ (H'.map backBigonEquiv.inv).f) =
      signedEntrance (FoamCat.forgetDegree.mapMat_.map
        (f ≫ r.matrix ≫ (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon)
          bigonEquiv.inv).f))
        (fun i => Fin.append (v (H.spectatorState parallelBigon i)) (bigonHalf H i)) := by
  let g := (H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f
  let g' := (H'.map (backBigonEquiv (P := P) (k := k)).inv).f
  have e₁ := Match.pullback_comp x y (h.plug parallelBigon.mirrorMatch) f' (r'.matrix ≫ g')
  have e₂ := Match.pullback_comp y (h.plug r2Strands.mirrorMatch)
    (h.plug parallelBigon.mirrorMatch) r'.matrix g'
  have e₃ := signedEntrance_comp_comp (FoamCat.forgetDegree.mapMat_.map f)
    (FoamCat.forgetDegree.mapMat_.map r.matrix) (FoamCat.forgetDegree.mapMat_.map g) s
    (fun i => v (H.spectatorState r2Strands i))
    (fun i => v (H.spectatorState parallelBigon i)) (bigonHalf H)
    ((preserves_recut r hv).map FoamCat.forgetDegree)
    (((H.map_preserves_spectator _).postcomp v).map FoamCat.forgetDegree)
  have e₄ : FoamCat.forgetDegree.mapMat_.map (f ≫ r.matrix ≫ g) =
      FoamCat.forgetDegree.mapMat_.map f ≫ FoamCat.forgetDegree.mapMat_.map r.matrix ≫
        FoamCat.forgetDegree.mapMat_.map g :=
    (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
  exact e₁.symm.trans ((congrArg₂ (· ≫ ·) hf
    (e₂.symm.trans (congrArg₂ (· ≫ ·) hr (back_insertion h)))).trans
      (e₃.trans (congrArg (signedEntrance · _) e₄.symm)))

/-- **MWW Lemma 3.11** (lines 586–601), the inductive step for removals. One bigon is removed first,
and `f'` removes the remaining ones with the sign of their half-state `s`. The exterior of the first
bigon records `s`. -/
theorem back_removal_step {m : ℕ} {X X' Y Y' : Diagram P k D} {H H' : DiagramContext P k Bool D}
    (x : X.Match X') (y : Y.Match Y') (h : H.Match H')
    (f : Y.complex.X ⟶ X.complex.X) (f' : Y'.complex.X ⟶ X'.complex.X)
    (s : Y.complex.X.ι → Fin m → Bool)
    (hf : y.pullback x f' = signedExit (FoamCat.forgetDegree.mapMat_.map f) s)
    (r : CubeRecut (H.plug r2Strands).complex Y.complex)
    (r' : CubeRecut (H'.plug r2Strands.mirror).complex Y'.complex)
    (hr : (h.plug r2Strands.mirrorMatch).pullback y r'.matrix =
      FoamCat.forgetDegree.mapMat_.map r.matrix)
    (v : H.SpectatorState → Fin m → Bool)
    (hv : ∀ i, v (H.spectatorState r2Strands i) = s (r.vertex i)) :
    (h.plug parallelBigon.mirrorMatch).pullback x
        ((H'.map backBigonEquiv.hom).f ≫ r'.matrix ≫ f') =
      signedExit (FoamCat.forgetDegree.mapMat_.map
        ((H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f ≫
          r.matrix ≫ f))
        (fun i => Fin.append (bigonHalf H i) (v (H.spectatorState parallelBigon i))) := by
  let g := (H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f
  let g' := (H'.map (backBigonEquiv (P := P) (k := k)).hom).f
  have e₁ := Match.pullback_comp (h.plug parallelBigon.mirrorMatch) (h.plug r2Strands.mirrorMatch)
    x g' (r'.matrix ≫ f')
  have e₂ := Match.pullback_comp (h.plug r2Strands.mirrorMatch) y x r'.matrix f'
  have e₃ := signedExit_comp_comp (FoamCat.forgetDegree.mapMat_.map g)
    (FoamCat.forgetDegree.mapMat_.map r.matrix) (FoamCat.forgetDegree.mapMat_.map f) (bigonHalf H)
    (fun i => v (H.spectatorState parallelBigon i))
    (fun i => v (H.spectatorState r2Strands i)) s
    (((H.map_preserves_spectator _).postcomp v).map FoamCat.forgetDegree)
    ((preserves_recut r hv).map FoamCat.forgetDegree)
  have e₄ : FoamCat.forgetDegree.mapMat_.map (g ≫ r.matrix ≫ f) =
      FoamCat.forgetDegree.mapMat_.map g ≫ FoamCat.forgetDegree.mapMat_.map r.matrix ≫
        FoamCat.forgetDegree.mapMat_.map f :=
    (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
  exact e₁.symm.trans ((congrArg₂ (· ≫ ·) (back_removal h)
    (e₂.symm.trans (congrArg₂ (· ≫ ·) hr hf))).trans
      (e₃.trans (congrArg (signedExit · _) e₄.symm)))

end ExoticS4.Gl2.Tangle.SweepAround
