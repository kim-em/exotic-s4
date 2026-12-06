module

public import ExoticS4.Paper.Handles.BoundaryLocalization
public import ExoticS4.Lib.Homological.DirectedComplex

/-! # The first-jet telescope uses shifted Hom complexes

Multiplication by the first squared-trace coefficient has bidegree `(-2,2)`.
At stage `r` use the shift `(2r,-2r)`, so the arrows whose cones enter the
fraction argument are maps of bidegree zero (X l.6042–6063, F l.3124–3126,
l.3151–3166).
-/

@[expose] public section

namespace ExoticS4.Handles

open DGCat

variable {k : Type} [Field k] {C D : DGCat k}

/-- The complex of numerators at the stage of `r` inverted first jets.
The reindexing is even in the homological grading and preserves `δ = h + q`. -/
@[reducible] def jetStage (V : GComplex k) (r : ℕ) : GComplex k where
  V := V.V
  deg h q := V.deg (h - 2 * r) (q + 2 * r)
  d := V.d
  sgn := V.sgn
  isInternal := V.isInternal_reindex
    ⟨fun p => (p.1 - 2 * r, p.2 + 2 * r), fun p => (p.1 + 2 * r, p.2 - 2 * r),
      fun p => by simp, fun p => by simp⟩
  d_sq := V.d_sq
  d_deg h q x hx := by
    simpa only [show h - 2 * r + 1 = h + 1 - 2 * r by omega] using V.d_deg _ _ x hx
  sgn_deg h q x hx := by
    have hpar : Int.negOnePow (h - 2 * r) = Int.negOnePow h := by
      rw [Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
    rw [V.sgn_deg _ _ _ hx, hpar]

/-- A bidegree-zero map at any of the shifted stages. -/
def jetStageMap {V W : GComplex k} (f : GComplex.Hom V W) (r : ℕ) :
    GComplex.Hom (jetStage V r) (jetStage W r) where
  f := f.f
  comm := f.comm
  deg_le _ _ _ hx := f.deg_le _ _ hx

/-- The transition on a coefficient module at an actual collar placement
(X l.6051–6063, l.7624–7632). The stage shift makes the first-jet action a
degree-zero map while leaving the differential unchanged. -/
def FirstJet.placedLeftNext (j : FirstJet C) (F : DGFunctor C D) (L : D.LeftModule)
    (b : C.Obj) (r : ℕ) :
    GComplex.Hom (jetStage (L.obj (F.obj b)) r) (jetStage (L.obj (F.obj b)) (r + 1)) where
  f := L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b))
  comm := LinearMap.ext fun x => by
    have hdeg := (F.map b b).deg_le _ _ (j.degree b)
    have hclosed := (F.map b b).map_closed (j.closed b)
    change L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b))
      ((L.obj (F.obj b)).d x) =
        (L.obj (F.obj b)).d (L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) x)
    rw [L.d_actL, hclosed, map_zero, LinearMap.zero_apply, zero_add,
      (D.Hom (F.obj b) (F.obj b)).sgn_deg (-2) 2 _ hdeg]
    norm_num
  deg_le _ _ _ hx := L.actL_mem (F.obj b) (F.obj b)
    ((F.map b b).deg_le _ _ (j.degree b)) hx (by omega) (by omega)

/-- Reading a coefficient map at the placed collar commutes with the first-jet
transition. This applies to the actual cap map once it has been supplied
(X l.6051–6063, l.7624–7632). -/
theorem FirstJet.placedLeftNext_natural {E : DGCat k} (j : FirstJet C) (F : DGFunctor C D)
    (G : DGFunctor D E) {L : D.LeftModule} {L' : E.LeftModule}
    (φ : L.Hom (G.restrictLeft L')) (b : C.Obj) (r : ℕ)
    (x : (jetStage (L.obj (F.obj b)) r).V) :
    (jetStageMap (φ.app (F.obj b)) (r + 1)).f ((j.placedLeftNext F L b r).f x) =
      (j.placedLeftNext (F.comp G) L' b r).f ((jetStageMap (φ.app (F.obj b)) r).f x) :=
  φ.app_actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) x

private def FirstJet.iterateLeftNext (j : FirstJet C) (F : DGFunctor C D) (L : D.LeftModule)
    (b : C.Obj) (r : ℕ) : (n : ℕ) →
      GComplex.Hom (jetStage (L.obj (F.obj b)) r) (jetStage (L.obj (F.obj b)) (r + n))
  | 0 => GComplex.Hom.id _
  | n + 1 => (j.placedLeftNext F L b (r + n)).comp (j.iterateLeftNext F L b r n)

private theorem FirstJet.iterateLeftNext_apply (j : FirstJet C) (F : DGFunctor C D)
    (L : D.LeftModule) (b : C.Obj) (r n : ℕ) (x : (L.obj (F.obj b)).V) :
    (j.iterateLeftNext F L b r n).f x = ((j.placedLeftNext F L b 0).f ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (j.placedLeftNext F L b 0).f ((j.iterateLeftNext F L b r n).f x) = _
    simpa only [pow_succ', mul_apply_eq_comp] using congrArg (j.placedLeftNext F L b 0).f ih

private def FirstJet.placedLeftStep (j : FirstJet C) (F : DGFunctor C D) (L : D.LeftModule)
    (b : C.Obj) (r s : ℕ) (h : r ≤ s) :
    GComplex.Hom (jetStage (L.obj (F.obj b)) r) (jetStage (L.obj (F.obj b)) s) :=
  Nat.add_sub_of_le h ▸ j.iterateLeftNext F L b r (s - r)

private theorem FirstJet.placedLeftStep_apply (j : FirstJet C) (F : DGFunctor C D)
    (L : D.LeftModule) (b : C.Obj) {r s : ℕ} (h : r ≤ s) (x : (L.obj (F.obj b)).V) :
    (j.placedLeftStep F L b r s h).f x = ((j.placedLeftNext F L b 0).f ^ (s - r)) x :=
  (show ∀ n (e : r + n = s),
      (e ▸ j.iterateLeftNext F L b r n :
        GComplex.Hom (jetStage (L.obj (F.obj b)) r) (jetStage (L.obj (F.obj b)) s)).f x =
        ((j.placedLeftNext F L b 0).f ^ n) x from
    fun n e => by cases e; exact j.iterateLeftNext_apply F L b r n x) _ (Nat.add_sub_of_le h)

/-- The coefficient telescope at an actual placed first jet. Take
`DirectedComplex.colimit` to invert this jet at the coefficient value
(X l.6051–6063, l.7624–7632, F l.3155–3179). -/
@[no_expose] def FirstJet.placedLeftStages (j : FirstJet C) (F : DGFunctor C D)
    (L : D.LeftModule) (b : C.Obj) : GComplex.DirectedComplex k ℕ where
  stage := jetStage (L.obj (F.obj b))
  transition r s h := j.placedLeftStep F L b r s h
  directedSystem :=
    { map_self := fun {r} x =>
        (j.placedLeftStep_apply F L b (r := r) (s := r) le_rfl x).trans
          (by simp only [Nat.sub_self, pow_zero, one_apply_eq_self])
      map_map := fun {t s r} hrs hst x =>
        let multiply := (j.placedLeftNext F L b 0).f
        calc
          _ = (multiply ^ (t - s)) ((j.placedLeftStep F L b r s hrs).f x) :=
            j.placedLeftStep_apply F L b hst _
          _ = (multiply ^ (t - s)) ((multiply ^ (s - r)) x) :=
            congrArg (multiply ^ (t - s)) (j.placedLeftStep_apply F L b hrs x)
          _ = (multiply ^ (t - r)) x := by
            rw [← mul_apply_eq_comp, ← pow_add, show t - s + (s - r) = t - r by omega]
          _ = _ := (j.placedLeftStep_apply F L b (hrs.trans hst) x).symm }

/-- Every coefficient stage uses the same cap value with its indicated shift. -/
theorem FirstJet.placedLeftStages_stage (j : FirstJet C) (F : DGFunctor C D)
    (L : D.LeftModule) (b : C.Obj) (r : ℕ) :
    (j.placedLeftStages F L b).stage r = jetStage (L.obj (F.obj b)) r := by
  unfold placedLeftStages
  rfl

/-- After forgetting the stage gradings, the transition multiplies the
numerator by the corresponding power of the placed first jet. -/
theorem FirstJet.placedLeftStages_transition (j : FirstJet C) (F : DGFunctor C D)
    (L : D.LeftModule) (b : C.Obj) {r s : ℕ} (h : r ≤ s) :
    HEq ((j.placedLeftStages F L b).transition r s h).f
      ((j.placedLeftNext F L b 0).f ^ (s - r)) :=
  heq_of_eq (LinearMap.ext fun x => j.placedLeftStep_apply F L b h x)

/-- The Hom-complex transition is the transition on a representable
(X l.8003–8014). -/
def FirstJet.placedNext (j : FirstJet C) (F : DGFunctor C D) (b : C.Obj) (a : D.Obj) (r : ℕ) :
    GComplex.Hom (jetStage (D.Hom a (F.obj b)) r)
      (jetStage (D.Hom a (F.obj b)) (r + 1)) :=
  j.placedLeftNext F (D.yoneda a) b r

/-- Every placement comparison commutes with a transition, including for both
incident slots of (13.1), X l.7997–8014. -/
theorem FirstJet.placedNext_natural {E : DGCat k} (j : FirstJet C) (F : DGFunctor C D)
    (G : DGFunctor D E) (b : C.Obj) (a : D.Obj) (r : ℕ)
    (x : (jetStage (D.Hom a (F.obj b)) r).V) :
    (jetStageMap (G.map a (F.obj b)) (r + 1)).f ((j.placedNext F b a r).f x) =
      (j.placedNext (F.comp G) b (G.obj a) r).f ((jetStageMap (G.map a (F.obj b)) r).f x) :=
  G.map_comp a (F.obj b) (F.obj b) x ((F.map b b).f (j.cycle b))

end ExoticS4.Handles
