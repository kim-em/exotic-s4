module

public import ExoticS4.Spikes.RoundingBirth
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.OrientationDictionary
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# The sphere disk birth in placed cap modules

A dg functor places the local foams in a seam category. The two exterior
coefficients may be arbitrary cap classes. Moving the lower disk through
the bar leaves the ordinary action of the composite surface on the upper
cap, with no representability or invertibility hypothesis (F l.692–706).
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.RoundingBirth

open CategoryTheory DGCat Gl2 Gl2.Tangle Gl2.Tangle.FoamCat TensorProduct

variable {R k B : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {I : Type} {W : I → FoamCat P k B} {C : DGCat k}
  (F : DGFunctor (dgCatOn (cx W)) C) (M : C.RightModule) (L : C.LeftModule)

/-- Insert the one-term foam in the target seam Hom (F l.601–609, 692–698). -/
def placed {i j : I} (u : W i ⟶ W j) : (C.Hom (F.obj i) (F.obj j)).H :=
  (F.map i j).mapH (((dgCatOn (cx W)).Hom i j).cls _ (letter_closed W u))

/-- The two actual actions at the equator with both exterior classes
retained (F l.692–698). -/
def placedPair {i j l : I} (u : W i ⟶ W j) (v : W j ⟶ W l)
    (m : (M.obj (F.obj l)).H) (x : (L.obj (F.obj i)).H) : (barTensor M L).H :=
  (barPair M L (F.obj j)).mapH₂ ((M.act _ _).mapH₂ m (placed F v))
    ((L.act _ _).mapH₂ (placed F u) x)

private theorem upper_actions {i j l : I} (u : W i ⟶ W j) (v : W j ⟶ W l)
    (m : (M.obj (F.obj l)).H) :
    (M.act _ _).mapH₂ ((M.act _ _).mapH₂ m (placed F v)) (placed F u) =
      (M.act _ _).mapH₂ m (placed F (u ≫ v)) := by
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls m
  simp only [placed, GComplex.Hom.mapH_cls, GComplex.Hom.mapH₂_cls]
  exact (M.obj _).cls_congr _ _ ((M.actR_actR _ _ _ _ _ z).trans
    (congrArg (M.actR _ _ z) ((F.map_comp i j l (letter W u) (letter W v)).symm.trans
      (congrArg (F.map i l).f (letter_comp W u v)))))

/-- The balanced class is the action of the single placed composite at
the lower cut, for arbitrary exterior cap modules (F l.692–698). -/
theorem placedPair_eq_lower {i j l : I} (u : W i ⟶ W j) (v : W j ⟶ W l)
    (m : (M.obj (F.obj l)).H) (x : (L.obj (F.obj i)).H) :
    placedPair F M L u v m x =
      (barPair M L (F.obj i)).mapH₂ ((M.act _ _).mapH₂ m (placed F (u ≫ v))) x :=
  (barPair_balance M L _ _ _).trans
    (congrArg (fun a => (barPair M L (F.obj i)).mapH₂ a x) (upper_actions F M u v m))

private theorem placed_zero {i l : I} : placed F (i := i) (j := l) 0 = 0 :=
  have hz : letter W (i := i) (j := l) 0 = 0 := map_zero (matrixIncl (cx W i) (cx W l))
  have hc := (((dgCatOn (cx W)).Hom i l).cls_eq_zero_iff_exists _
    (letter_closed W (i := i) (j := l) 0)).2 ⟨0, (map_zero _).trans hz.symm⟩
  (congrArg (F.map i l).mapH hc).trans (map_zero _)

private theorem letter_id (i : I) : letter W (𝟙 (W i)) = (dgCatOn (cx W)).id i :=
  congrArg (matrixIncl (cx W i) (cx W i)) (funext fun a => funext fun b =>
    (@Subsingleton.elim Unit _ a b) ▸ (Mat_.id_apply_self (cx W i).X a).symm)

private theorem upper_id {i : I} (m : (M.obj (F.obj i)).H) :
    (M.act _ _).mapH₂ m (placed F (𝟙 (W i))) = m := by
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls m
  simp only [placed, GComplex.Hom.mapH_cls, GComplex.Hom.mapH₂_cls]
  exact (M.obj _).cls_congr _ _ ((congrArg (M.actR _ _ z)
    ((congrArg (F.map i i).f (letter_id i)).trans (F.map_id i))).trans (M.actR_id _ _))


private theorem placed_neg {i j : I} (u : W i ⟶ W j) :
    placed F (-u) = -placed F u :=
  let A := (dgCatOn (cx W)).Hom i j
  have he : letter W (-u) = -letter W u :=
    map_neg (matrixIncl (cx W i) (cx W j)) (Cx.singleMap u 0).f
  have hc : A.cls _ (letter_closed W (-u)) = -A.cls _ (letter_closed W u) :=
    A.cls_congr _ (by rw [map_neg, letter_closed, neg_zero]) he
  (congrArg (F.map i j).mapH hc).trans (map_neg _ _)

open SphereIndex

variable (X : FoamCat P k B) (J : DGFunctor (dgCatOn (cx (sphereWeb X))) C)

/-- The undotted sphere vanishes in the placed bar for any exterior
coefficients, including in nonrepresentable caps (F l.692–698). -/
theorem placed_undotted (m : (M.obj (J.obj target)).H) (x : (L.obj (J.obj source)).H) :
    placedPair J M L (i := source) (j := equator) (l := target) X.circleCup X.circleCap m x = 0 :=
  (placedPair_eq_lower J M L (i := source) (j := equator) (l := target)
    X.circleCup X.circleCap m x).trans (by
      erw [X.circleCup_cap, placed_zero, map_zero, map_zero, LinearMap.zero_apply])

/-- A dot on the same upper hemisphere gives the original exterior
pairing at the source, with its original shift and its two actual cap
classes. This comparison also holds when that pairing vanishes
(F l.692–698, 709–713). -/
theorem placed_dotted (m : (M.obj (J.obj source)).H) (x : (L.obj (J.obj source)).H) :
    placedPair J M L (i := source) (j := equator) (l := source) X.circleCup X.circleDotCap m x =
      (barPair M L (J.obj source)).mapH₂ m x :=
  (placedPair_eq_lower J M L (i := source) (j := equator) (l := source)
    X.circleCup X.circleDotCap m x).trans (by erw [X.circleCup_dotCap, upper_id])


/-- The two Morse phases and the shaded dot convention act on the actual
bar pair by the parity in `Web.phase_sphere` (F l.692–698, 1272–1283).
At the ordinary local chart all three signs are positive. -/
theorem placed_dotted_phases (cup cap : Bool) (dot : DotConvention)
    (m : (M.obj (J.obj source)).H) (x : (L.obj (J.obj source)).H) :
    placedPair J M L (i := source) (j := equator) (l := source)
        (if cup then -X.circleCup else X.circleCup)
        (if cap.xor (dot == .dual) then -X.circleDotCap else X.circleDotCap) m x =
      if (cup.xor cap).xor (dot == .dual) then -((barPair M L (J.obj source)).mapH₂ m x)
      else (barPair M L (J.obj source)).mapH₂ m x := by
  have h := placed_dotted M L X J m x
  unfold placedPair at h ⊢
  have hu := placed_neg J (i := source) (j := equator) X.circleCup
  have hv := placed_neg J (i := equator) (j := source) X.circleDotCap
  cases cup <;> cases cap <;> cases dot <;>
    simp (config := { decide := true }) [h]
  all_goals try erw [hu]
  all_goals try erw [hv]
  all_goals simp only [map_neg, LinearMap.neg_apply, neg_neg, h]

end ExoticS4.Spikes.RoundingBirth
