/-
Bigraded chain compatibility of bar reassociation, Route S K.0.
Paper F l.214-216, 662-690; X l.253-258.
-/
module
public import ExoticS4.Lib.Strict.BarReassociateLinear
public import ExoticS4.Lib.Homological.GComplexInverse
/-!
# Differential and grading compatibility of bar reassociation

The inverse-direction linear comparison from `BarReassociateLinear` commutes
with the complete differential: the interior differential and both endpoint
faces of the inner bar are retained before lifting to the exterior bar.
`barAssoc` and `barAssocInv` package mutually inverse objectwise bigraded
chain maps. `associatorHom` and `associatorInvHom` package them as inverse
strict bimodule maps with both exterior naturality laws. Naturality in maps
of the three input bimodules and bicategory coherence remain separate obligations.
-/

@[expose] public section
set_option maxSynthPendingDepth 16
namespace ExoticS4.Strict.Bimodule.BarReassociate
open TensorProduct DirectSum DGCat DGCat.BarEndpoint
variable {k : Type} [CommRing k] {C D E F : DGCat k}

/-- Evaluation of the insertion family. -/
theorem assocInsert_apply (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V)
    (e : E.Obj) (q : (Q.obj d e).V) :
    assocInsert P Q c t d v e q = barLayerIncl (Q.right e) (P.left c) t
      (layerGen (Q.right e) (barT (P.left c) t) d q v) := rfl

/-- The residual left action of a composite, as a bilinear map. -/
theorem tensor_actL (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (e e' : E.Obj) (g : (E.Hom e e').V) (x : (tensorObj P Q c e).V) :
    ((P.tensor Q).left c).actL e e' g x = P.barActL Q c e e' g x := by
  change TensorProduct.lift (P.barActL Q c e e') (g ⊗ₜ x) = _
  exact TensorProduct.lift.tmul g x

/-- Inserting a final string respects the exterior left action. -/
theorem assocInsert_natural (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V)
    (e e' : E.Obj) (g : (E.Hom e e').V) (q : (Q.obj d e).V) :
    assocInsert P Q c t d v e' ((Q.left d).actL e e' g q) =
      ((P.tensor Q).left c).actL e e' g (assocInsert P Q c t d v e q) := by
  rw [tensor_actL]
  erw [assocInsert_apply, assocInsert_apply, barActL_apply, barMapFirst_incl,
    mapFirstLayerW_gen]
  rfl

/-- Differential of length-zero insertion. -/
theorem assocInsert_d_zero (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (d : D.Obj) (v : (P.obj c d).V) (e : E.Obj) (q : (Q.obj d e).V) :
    (tensorObj P Q c e).d (assocInsert P Q c 0 d v e q) =
      assocInsert P Q c 0 d v e ((Q.obj d e).d q) +
        assocInsert P Q c 0 d ((P.obj c d).d v) e ((Q.obj d e).sgn q) := by
  erw [assocInsert_apply, barTensor_d_layerIncl_zero, layerW_d_gen, map_add,
    assocInsert_apply, assocInsert_apply]
  rfl

/-- Differential of insertion at a positive inner bar length. -/
theorem assocInsert_d_succ (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (t : ℕ) (d d' : D.Obj) (a : (D.Hom d' d).V)
    (v : (barT (P.left c) t d').V) (e : E.Obj) (q : (Q.obj d e).V) :
    let w := barGen D (barT (P.left c) t) d d' a v
    (tensorObj P Q c e).d (assocInsert P Q c (t + 1) d w e q) =
      assocInsert P Q c (t + 1) d w e ((Q.obj d e).d q) +
        assocInsert P Q c (t + 1) d ((barT (P.left c) (t + 1) d).d w) e
          ((Q.obj d e).sgn q) +
        assocInsert P Q c t d (barFace (P.left c) t d w) e ((Q.obj d e).sgn q) -
        assocInsert P Q c t d' v e ((Q.right e).actR d' d ((Q.obj d e).sgn q) a) := by
  dsimp only
  erw [assocInsert_apply P Q c (t + 1) d _ e q]
  erw [barTensor_d_layerIncl_succ (Q.right e) (P.left c)]
  erw [layerW_d_gen (Q.right e) (barT (P.left c) (t + 1))]
  erw [barOuterW_gen (Q.right e) (barT (P.left c) t) (barFace (P.left c) t)]
  erw [barActRightL_gen (Q.right e) (barT (P.left c) t)]
  erw [map_add, map_sub]
  exact (add_sub_assoc _ _ _).symm


/-- Leibniz rule for the insertion pairing in inner length zero. -/
theorem assocPair_d_zero (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (d : D.Obj) (y : (tensorObj Q R d f).V)
    (v : (P.obj c d).V) :
    (tensorObj (P.tensor Q) R c f).d (assocPair P Q R c f 0 d y v) =
      assocPair P Q R c f 0 d ((tensorObj Q R d f).d y) v +
        assocPair P Q R c f 0 d ((tensorObj Q R d f).sgn y) ((P.obj c d).d v) := by
  have h := barMapV_d false (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocInsert P Q c 0 d v)
    (fun e => assocInsert P Q c 0 d ((P.obj c d).d v) e ∘ₗ (Q.obj d e).sgn)
    (fun e e' g q => assocInsert_natural P Q c 0 d v e e' g q)
    (fun e q => by
      simp only [sg_false, one_smul]
      change (tensorObj P Q c e).d (assocInsert P Q c 0 d v e q) -
        assocInsert P Q c 0 d v e ((Q.obj d e).d q) =
          assocInsert P Q c 0 d ((P.obj c d).d v) e ((Q.obj d e).sgn q)
      exact sub_eq_iff_eq_add'.mpr (assocInsert_d_zero P Q c d v e q)) y
  simp only [sg_false, one_smul, Bool.not_false] at h
  erw [barMapV_parity (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocInsert P Q c 0 d ((P.obj c d).d v))] at h
  exact sub_eq_iff_eq_add'.mp h


/-- The three endpoint terms in a positive-length differential. -/
noncomputable def assocBoundary (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (t : ℕ) (d d' : D.Obj) (a : (D.Hom d' d).V)
    (v : (barT (P.left c) t d').V) :
    ∀ e, (Q.obj d e).V →ₗ[k] (tensorObj P Q c e).V :=
  let w := barGen D (barT (P.left c) t) d d' a v
  assocInsert P Q c (t + 1) d ((barT (P.left c) (t + 1) d).d w) +
    assocInsert P Q c t d (barFace (P.left c) t d w) -
      (fun e => assocInsert P Q c t d' v e ∘ₗ ((Q.right e).actR d' d).flip a)

/-- The differential error is the boundary family after the parity operator. -/
theorem assocBoundary_spec (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (t : ℕ) (d d' : D.Obj) (a : (D.Hom d' d).V)
    (v : (barT (P.left c) t d').V) (e : E.Obj) (q : (Q.obj d e).V) :
    let w := barGen D (barT (P.left c) t) d d' a v
    (tensorObj P Q c e).d (assocInsert P Q c (t + 1) d w e q) -
      assocInsert P Q c (t + 1) d w e ((Q.obj d e).d q) =
        assocBoundary P Q c t d d' a v e ((Q.obj d e).sgn q) := by
  dsimp only
  erw [assocInsert_d_succ P Q c t d d' a v e q]
  dsimp only [assocBoundary, Pi.add_apply, Pi.sub_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply]
  abel

/-- Lifting the three endpoint terms to the exterior bar. -/
theorem assocBoundary_bar (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d d' : D.Obj) (a : (D.Hom d' d).V)
    (v : (barT (P.left c) t d').V) (y : (tensorObj Q R d f).V) :
    let w := barGen D (barT (P.left c) t) d d' a v
    barMapV false (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
        (assocBoundary P Q c t d d' a v) y =
      assocPair P Q R c f (t + 1) d y ((barT (P.left c) (t + 1) d).d w) +
        assocPair P Q R c f t d y (barFace (P.left c) t d w) -
        assocPair P Q R c f t d'
          (barMapV false (R.right f) (L := Q.left d) (L' := Q.left d')
            (fun e => ((Q.right e).actR d' d).flip a) y) v := by
  dsimp only
  change (barMapLinear false (R.right f) (Q.left d) ((P.tensor Q).left c))
    (assocInsert P Q c (t + 1) d
        ((barT (P.left c) (t + 1) d).d (barGen D (barT (P.left c) t) d d' a v)) +
      assocInsert P Q c t d (barFace (P.left c) t d
        (barGen D (barT (P.left c) t) d d' a v)) -
      (fun e => assocInsert P Q c t d' v e ∘ₗ ((Q.right e).actR d' d).flip a)) y = _
  erw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  exact congrArg (fun z =>
    assocPair P Q R c f (t + 1) d y
      ((barT (P.left c) (t + 1) d).d (barGen D (barT (P.left c) t) d d' a v)) +
    assocPair P Q R c f t d y
      (barFace (P.left c) t d (barGen D (barT (P.left c) t) d d' a v)) - z)
    (barMapV_comp false false (R.right f) (L := Q.left d) (L' := Q.left d')
      (L'' := (P.tensor Q).left c) (assocInsert P Q c t d' v)
      (fun e => ((Q.right e).actR d' d).flip a) y).symm

/-- Leibniz rule, with the two inner faces, on a positive-length string. -/
theorem assocPair_d_succ (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d d' : D.Obj) (a : (D.Hom d' d).V)
    (v : (barT (P.left c) t d').V) (y : (tensorObj Q R d f).V) :
    let w := barGen D (barT (P.left c) t) d d' a v
    (tensorObj (P.tensor Q) R c f).d (assocPair P Q R c f (t + 1) d y w) =
      assocPair P Q R c f (t + 1) d ((tensorObj Q R d f).d y) w +
        assocPair P Q R c f (t + 1) d ((tensorObj Q R d f).sgn y)
          ((barT (P.left c) (t + 1) d).d w) +
        assocPair P Q R c f t d ((tensorObj Q R d f).sgn y)
          (barFace (P.left c) t d w) -
        assocPair P Q R c f t d'
          (barMapV false (R.right f) (L := Q.left d) (L' := Q.left d')
            (fun e => ((Q.right e).actR d' d).flip a) ((tensorObj Q R d f).sgn y)) v := by
  dsimp only
  have h := barMapV_d false (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocInsert P Q c (t + 1) d (barGen D (barT (P.left c) t) d d' a v))
    (fun e => assocBoundary P Q c t d d' a v e ∘ₗ (Q.obj d e).sgn)
    (fun e e' g q => assocInsert_natural P Q c (t + 1) d
      (barGen D (barT (P.left c) t) d d' a v) e e' g q)
    (fun e q => by
      simp only [sg_false, one_smul]
      change (tensorObj P Q c e).d
          (assocInsert P Q c (t + 1) d (barGen D (barT (P.left c) t) d d' a v) e q) -
        assocInsert P Q c (t + 1) d (barGen D (barT (P.left c) t) d d' a v) e
          ((Q.obj d e).d q) = assocBoundary P Q c t d d' a v e ((Q.obj d e).sgn q)
      exact assocBoundary_spec P Q c t d d' a v e q) y
  simp only [sg_false, one_smul, Bool.not_false] at h
  erw [barMapV_parity (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocBoundary P Q c t d d' a v)] at h
  refine (sub_eq_iff_eq_add'.mp h).trans ?_
  erw [LinearMap.comp_apply, assocBoundary_bar P Q R c f t d d' a v]
  abel

/-- The remaining right action of a composite. -/
theorem tensor_actR (P : Bimodule C D) (Q : Bimodule D E)
    (a b : C.Obj) (e : E.Obj) (x : (tensorObj P Q b e).V) (g : (C.Hom a b).V) :
    ((P.tensor Q).right e).actR a b x g = P.barActR (Q.right e) a b x g := by
  change TensorProduct.lift (P.barActR (Q.right e) a b) (x ⊗ₜ g) = _
  exact TensorProduct.lift.tmul x g

/-- Compatibility with the differential on the first inner layer. -/
theorem assocLayer_d_zero (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    assocLayer P Q R c f 0 ∘ₗ (barLayer ((Q.tensor R).right f) (P.left c) 0).d =
      (tensorObj (P.tensor Q) R c f).d ∘ₗ assocLayer P Q R c f 0 :=
  layerW_ext fun d y v => by
    erw [LinearMap.comp_apply, LinearMap.comp_apply,
      layerW_d_gen ((Q.tensor R).right f) (P.left c).obj, map_add,
      assocLayer_gen P Q R c f 0 d, assocLayer_gen P Q R c f 0 d]
    exact (assocPair_d_zero P Q R c f d y v).symm.trans
      (congrArg (tensorObj (P.tensor Q) R c f).d
        (assocLayer_gen P Q R c f 0 d y v).symm)

/-- Compatibility with the differential and inner faces on positive layers. -/
theorem assocLayer_d_succ (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) :
    assocLayer P Q R c f (t + 1) ∘ₗ
        (barLayer ((Q.tensor R).right f) (P.left c) (t + 1)).d +
      assocLayer P Q R c f t ∘ₗ barOuter ((Q.tensor R).right f) (P.left c) t =
        (tensorObj (P.tensor Q) R c f).d ∘ₗ assocLayer P Q R c f (t + 1) :=
  layerW_ext₂ fun d d' y a v => by
    change assocLayer P Q R c f (t + 1)
        ((layerW ((Q.tensor R).right f) (barStep D (barT (P.left c) t))).d
          (layerGen ((Q.tensor R).right f) (barStep D (barT (P.left c) t)) d y
            (barGen D (barT (P.left c) t) d d' a v))) +
      assocLayer P Q R c f t
        (barOuterW ((Q.tensor R).right f) (barT (P.left c) t) (barFace (P.left c) t)
          (layerGen ((Q.tensor R).right f) (barStep D (barT (P.left c) t)) d y
            (barGen D (barT (P.left c) t) d d' a v))) =
      (tensorObj (P.tensor Q) R c f).d (assocLayer P Q R c f (t + 1)
        (layerGen ((Q.tensor R).right f) (barStep D (barT (P.left c) t)) d y
          (barGen D (barT (P.left c) t) d d' a v)))
    erw [layerW_d_gen ((Q.tensor R).right f) (barStep D (barT (P.left c) t)),
      barOuterW_gen ((Q.tensor R).right f) (barT (P.left c) t) (barFace (P.left c) t),
      barActRightL_gen ((Q.tensor R).right f) (barT (P.left c) t)]
    erw [map_add, map_sub,
      assocLayer_gen P Q R c f (t + 1) d, assocLayer_gen P Q R c f (t + 1) d,
      assocLayer_gen P Q R c f t d, assocLayer_gen P Q R c f t d',
      assocLayer_gen P Q R c f (t + 1) d]
    have hact := (tensor_actR Q R d' d f ((tensorObj Q R d f).sgn y) a).trans
      (barActR_apply Q (R.right f) d' d ((tensorObj Q R d f).sgn y) a)
    have hpair := congrArg (fun z => assocPair P Q R c f t d' z v) hact
    have hsum := congrArg (fun z =>
      assocPair P Q R c f (t + 1) d ((tensorObj Q R d f).d y)
        (barGen D (barT (P.left c) t) d d' a v) +
      assocPair P Q R c f (t + 1) d ((tensorObj Q R d f).sgn y)
        ((barT (P.left c) (t + 1) d).d (barGen D (barT (P.left c) t) d d' a v)) +
      (assocPair P Q R c f t d ((tensorObj Q R d f).sgn y)
        (barFace (P.left c) t d (barGen D (barT (P.left c) t) d d' a v)) - z)) hpair
    exact hsum.trans
      ((add_sub_assoc _ _ _).symm.trans (assocPair_d_succ P Q R c f t d d' a v y).symm)


/-- The full Fubini comparison commutes with the total bar differential. -/
theorem assocV_comm (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    assocV P Q R c f ∘ₗ (tensorObj P (Q.tensor R) c f).d =
      (tensorObj (P.tensor Q) R c f).d ∘ₗ assocV P Q R c f :=
  barTensor_ext fun t x => by
    change assocV P Q R c f
      ((barTensor ((Q.tensor R).right f) (P.left c)).d
        (barLayerIncl ((Q.tensor R).right f) (P.left c) t x)) =
      (tensorObj (P.tensor Q) R c f).d
        (assocV P Q R c f (barLayerIncl ((Q.tensor R).right f) (P.left c) t x))
    cases t with
    | zero =>
      erw [barTensor_d_layerIncl_zero ((Q.tensor R).right f) (P.left c),
        assocV_incl P Q R c f 0, assocV_incl P Q R c f 0]
      exact LinearMap.congr_fun (assocLayer_d_zero P Q R c f) x
    | succ t =>
      erw [barTensor_d_layerIncl_succ ((Q.tensor R).right f) (P.left c), map_add,
        assocV_incl P Q R c f (t + 1), assocV_incl P Q R c f t,
        assocV_incl P Q R c f (t + 1)]
      exact LinearMap.congr_fun (assocLayer_d_succ P Q R c f t) x

/-- Insertion adds the bidegrees of its two inputs. -/
theorem assocInsert_mem (P : Bimodule C D) (Q : Bimodule D E) (c : C.Obj)
    (t : ℕ) (d : D.Obj) (v : (barT (P.left c) t d).V)
    (e : E.Obj) (q : (Q.obj d e).V) {h₁ q₁ h₂ q₂ : ℤ}
    (hq : q ∈ (Q.obj d e).deg h₁ q₁) (hv : v ∈ (barT (P.left c) t d).deg h₂ q₂) :
    assocInsert P Q c t d v e q ∈ (tensorObj P Q c e).deg (h₁ + h₂) (q₁ + q₂) :=
  barLayerIncl_mem (Q.right e) (P.left c) t
    (layerGen_mem (Q.right e) (barT (P.left c) t) d hq hv rfl rfl)

/-- The outer lift also adds both bidegrees. -/
theorem assocPair_mem (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (t : ℕ) (d : D.Obj)
    (y : (tensorObj Q R d f).V) (v : (barT (P.left c) t d).V) {h₁ q₁ h₂ q₂ : ℤ}
    (hy : y ∈ (tensorObj Q R d f).deg h₁ q₁)
    (hv : v ∈ (barT (P.left c) t d).deg h₂ q₂) :
    assocPair P Q R c f t d y v ∈
      (tensorObj (P.tensor Q) R c f).deg (h₁ + h₂) (q₁ + q₂) :=
  barMapV_bideg false h₂ q₂ (R.right f) (L := Q.left d) (L' := (P.tensor Q).left c)
    (assocInsert P Q c t d v) (fun e _ _ q hq => assocInsert_mem P Q c t d v e q hq hv)
      h₁ q₁ y hy

/-- Reassociation preserves both gradings on the full bar. -/
theorem assocV_deg (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (h q : ℤ) (x : (tensorObj P (Q.tensor R) c f).V)
    (hx : x ∈ (tensorObj P (Q.tensor R) c f).deg h q) :
    assocV P Q R c f x ∈ (tensorObj (P.tensor Q) R c f).deg h q := by
  refine barTensor_deg_le
    (S := ((tensorObj (P.tensor Q) R c f).deg h q).comap (assocV P Q R c f))
      (fun t y hy => ?_) hx
  change assocV P Q R c f (barLayerIncl ((Q.tensor R).right f) (P.left c) t y) ∈
    (tensorObj (P.tensor Q) R c f).deg h q
  erw [assocV_incl P Q R c f t]
  refine layerW_deg_le
    (S := ((tensorObj (P.tensor Q) R c f).deg h q).comap (assocLayer P Q R c f t))
      (fun d h₁ q₁ z v hz hv => ?_) hy
  change assocLayer P Q R c f t
    (layerGen ((Q.tensor R).right f) (barT (P.left c) t) d z v) ∈
      (tensorObj (P.tensor Q) R c f).deg h q
  erw [assocLayer_gen P Q R c f t d z v]
  convert assocPair_mem P Q R c f t d z v hz hv using 1
  congr 1 <;> omega

/-- The inverse-direction bar associator as a bigraded chain map. -/
noncomputable def assocHomInv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    GComplex.Hom (tensorObj P (Q.tensor R) c f) (tensorObj (P.tensor Q) R c f) where
  f := assocV P Q R c f
  comm := assocV_comm P Q R c f
  deg_le := assocV_deg P Q R c f

end ExoticS4.Strict.Bimodule.BarReassociate

namespace ExoticS4.Strict.Bimodule
open DGCat
variable {k : Type} [CommRing k] {C D E F : DGCat k}

/-- The inverse-direction objectwise dg bar reassociation (F l.214-216, 662-690). -/
noncomputable def barAssocInv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    GComplex.Hom (tensorObj P (Q.tensor R) c f) (tensorObj (P.tensor Q) R c f) :=
  BarReassociate.assocHomInv P Q R c f

/-- The objectwise dg bar associator, in the usual direction. -/
noncomputable def barAssoc (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    GComplex.Hom (tensorObj (P.tensor Q) R c f) (tensorObj P (Q.tensor R) c f) :=
  (barAssocInv P Q R c f).inverse
    ⟨BarReassociate.assocV_injective P Q R c f,
      BarReassociate.assocV_surjective P Q R c f⟩

/-- The dg associator has the already constructed linear Fubini equivalence. -/
theorem barAssoc_f (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) :
    (barAssoc P Q R c f).f = (barAssocLinear P Q R c f).toLinearMap := rfl

/-- Reassociation and its inverse cancel on every element. -/
theorem barAssoc_inv_apply (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (x : (tensorObj P (Q.tensor R) c f).V) :
    (barAssoc P Q R c f).f ((barAssocInv P Q R c f).f x) = x :=
  (barAssocInv P Q R c f).inverse_apply _ x

/-- The inverse cancellation law. -/
theorem barAssoc_apply_inv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) (x : (tensorObj (P.tensor Q) R c f).V) :
    (barAssocInv P Q R c f).f ((barAssoc P Q R c f).f x) = x :=
  (barAssocInv P Q R c f).apply_inverse _ x

/-- The inverse-direction comparison is a quasi-isomorphism. -/
theorem barAssocInv_quasiIso (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) : (barAssocInv P Q R c f).QuasiIso :=
  (barAssocInv P Q R c f).quasiIso_of_bijective
    ⟨BarReassociate.assocV_injective P Q R c f,
      BarReassociate.assocV_surjective P Q R c f⟩

/-- The dg associator is an objectwise quasi-isomorphism over every commutative ring. -/
theorem barAssoc_quasiIso (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) : (barAssoc P Q R c f).QuasiIso :=
  (barAssoc P Q R c f).quasiIso_of_bijective (barAssocLinear P Q R c f).bijective

end ExoticS4.Strict.Bimodule

namespace ExoticS4.Strict.Bimodule.BarReassociate
open DGCat
variable {k : Type} [CommRing k] {C D E F : DGCat k}

/-- The insertion pairing commutes with the final exterior action. -/
theorem assocPair_left (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f f' : F.Obj) (g : (F.Hom f f').V) (t : ℕ) (d : D.Obj)
    (y : (tensorObj Q R d f).V) (v : (barT (P.left c) t d).V) :
    assocPair P Q R c f' t d (Q.barActL R d f f' g y) v =
      (P.tensor Q).barActL R c f f' g (assocPair P Q R c f t d y v) :=
  (LinearMap.congr_fun (barMapFirst_barMapV (M := R.right f) (M' := R.right f')
    (fun e => (R.left e).actL f f' g) (L := Q.left d) (L' := (P.tensor Q).left c)
      (assocInsert P Q c t d v)) y).symm

/-- Full reassociation commutes with every exterior target arrow. -/
theorem assocV_left (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f f' : F.Obj) (g : (F.Hom f f').V)
    (x : (tensorObj P (Q.tensor R) c f).V) :
    assocV P Q R c f' (P.barActL (Q.tensor R) c f f' g x) =
      (P.tensor Q).barActL R c f f' g (assocV P Q R c f x) := by
  suffices h : assocV P Q R c f' ∘ₗ P.barActL (Q.tensor R) c f f' g =
      (P.tensor Q).barActL R c f f' g ∘ₗ assocV P Q R c f from LinearMap.congr_fun h x
  refine barTensor_ext fun t z => ?_
  change assocV P Q R c f'
      (barMapFirst (fun d => ((Q.tensor R).left d).actL f f' g) (P.left c)
        (barLayerIncl ((Q.tensor R).right f) (P.left c) t z)) =
    (P.tensor Q).barActL R c f f' g
      (assocV P Q R c f (barLayerIncl ((Q.tensor R).right f) (P.left c) t z))
  erw [barMapFirst_incl, assocV_incl P Q R c f' t, assocV_incl P Q R c f t]
  suffices h : assocLayer P Q R c f' t ∘ₗ
        mapFirstLayerW (fun d => ((Q.tensor R).left d).actL f f' g) (barT (P.left c) t) =
      (P.tensor Q).barActL R c f f' g ∘ₗ assocLayer P Q R c f t from
    LinearMap.congr_fun h z
  refine layerW_ext fun d y v => ?_
  change assocLayer P Q R c f' t
      (mapFirstLayerW (fun d => ((Q.tensor R).left d).actL f f' g) (barT (P.left c) t)
        (layerGen ((Q.tensor R).right f) (barT (P.left c) t) d y v)) =
    (P.tensor Q).barActL R c f f' g
      (assocLayer P Q R c f t (layerGen ((Q.tensor R).right f) (barT (P.left c) t) d y v))
  erw [mapFirstLayerW_gen, assocLayer_gen P Q R c f' t d]
  exact (congrArg (fun w => assocPair P Q R c f' t d w v)
    (tensor_actL Q R d f f' g y)).trans
      ((assocPair_left P Q R c f f' g t d y v).trans
        (congrArg ((P.tensor Q).barActL R c f f' g)
          (assocLayer_gen P Q R c f t d y v).symm))

/-- Insertion commutes with an exterior source arrow on the final factor. -/
theorem assocInsert_right (P : Bimodule C D) (Q : Bimodule D E) (a b : C.Obj)
    (h : (C.Hom a b).V) (t : ℕ) (d : D.Obj)
    (v : (barT (P.left b) t d).V) (e : E.Obj) (q : (Q.obj d e).V) :
    P.barActR (Q.right e) a b (assocInsert P Q b t d v e q) h =
      assocInsert P Q a t d
        (mapT false (L := P.left b) (L' := P.left a)
          (fun d => ((P.right d).actR a b).flip h) t d v) e q := by
  change barMapV false (Q.right e) (L := P.left b) (L' := P.left a)
    (fun d => ((P.right d).actR a b).flip h)
      (barLayerIncl (Q.right e) (P.left b) t
        (layerGen (Q.right e) (barT (P.left b) t) d q v)) = _
  erw [barMapV_incl, mapLayerW_gen, par_false]
  rfl

/-- The exterior-bar pairing commutes with the exterior source action. -/
theorem assocPair_right (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (a b : C.Obj) (h : (C.Hom a b).V) (f : F.Obj) (t : ℕ) (d : D.Obj)
    (y : (tensorObj Q R d f).V) (v : (barT (P.left b) t d).V) :
    assocPair P Q R a f t d y
        (mapT false (L := P.left b) (L' := P.left a)
          (fun d => ((P.right d).actR a b).flip h) t d v) =
      (P.tensor Q).barActR (R.right f) a b (assocPair P Q R b f t d y v) h :=
  (barMapV_congr false (R.right f) (L := Q.left d) (L' := (P.tensor Q).left a)
    (g := assocInsert P Q a t d
      (mapT false (L := P.left b) (L' := P.left a)
        (fun d => ((P.right d).actR a b).flip h) t d v))
    (g' := fun e => (((P.tensor Q).right e).actR a b).flip h ∘ₗ assocInsert P Q b t d v e)
    (fun e q => ((tensor_actR P Q a b e (assocInsert P Q b t d v e q) h).trans
      (assocInsert_right P Q a b h t d v e q)).symm) y).trans
        (barMapV_comp false false (R.right f) (L := Q.left d)
          (L' := (P.tensor Q).left b) (L'' := (P.tensor Q).left a)
          (fun e => (((P.tensor Q).right e).actR a b).flip h)
          (assocInsert P Q b t d v) y).symm

/-- Full reassociation commutes with every exterior source arrow. -/
theorem assocV_right (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (a b : C.Obj) (h : (C.Hom a b).V) (f : F.Obj)
    (x : (tensorObj P (Q.tensor R) b f).V) :
    assocV P Q R a f (P.barActR ((Q.tensor R).right f) a b x h) =
      (P.tensor Q).barActR (R.right f) a b (assocV P Q R b f x) h := by
  suffices hEq : assocV P Q R a f ∘ₗ (P.barActR ((Q.tensor R).right f) a b).flip h =
      ((P.tensor Q).barActR (R.right f) a b).flip h ∘ₗ assocV P Q R b f from
    LinearMap.congr_fun hEq x
  refine barTensor_ext fun t z => ?_
  change assocV P Q R a f
      (barMapV false ((Q.tensor R).right f) (L := P.left b) (L' := P.left a)
        (fun d => ((P.right d).actR a b).flip h)
          (barLayerIncl ((Q.tensor R).right f) (P.left b) t z)) =
    (P.tensor Q).barActR (R.right f) a b
      (assocV P Q R b f (barLayerIncl ((Q.tensor R).right f) (P.left b) t z)) h
  erw [barMapV_incl, assocV_incl P Q R a f t, assocV_incl P Q R b f t]
  suffices hEq : assocLayer P Q R a f t ∘ₗ
        mapLayer false ((Q.tensor R).right f) (L := P.left b) (L' := P.left a)
          (fun d => ((P.right d).actR a b).flip h) t =
      ((P.tensor Q).barActR (R.right f) a b).flip h ∘ₗ assocLayer P Q R b f t from
    LinearMap.congr_fun hEq z
  refine layerW_ext fun d y v => ?_
  change assocLayer P Q R a f t
      (mapLayerW false ((Q.tensor R).right f)
        (mapT false (L := P.left b) (L' := P.left a)
          (fun d => ((P.right d).actR a b).flip h) t)
          (layerGen ((Q.tensor R).right f) (barT (P.left b) t) d y v)) =
    (P.tensor Q).barActR (R.right f) a b
      (assocLayer P Q R b f t
        (layerGen ((Q.tensor R).right f) (barT (P.left b) t) d y v)) h
  erw [mapLayerW_gen, par_false, assocLayer_gen P Q R a f t d]
  exact (assocPair_right P Q R a b h f t d y v).trans
    (congrArg (((P.tensor Q).barActR (R.right f) a b).flip h)
      (assocLayer_gen P Q R b f t d y v).symm)

end ExoticS4.Strict.Bimodule.BarReassociate

namespace ExoticS4.Strict.Bimodule
open TensorProduct DGCat
variable {k : Type} [CommRing k] {C D E F : DGCat k}

/-- An objectwise bijective strict bimodule map has a strict bimodule inverse. -/
noncomputable def Hom.inverse {P Q : Bimodule C D} (φ : Hom P Q)
    (hφ : ∀ c d, Function.Bijective (φ.app c d).f) : Hom Q P where
  app c d := (φ.app c d).inverse (hφ c d)
  natural_right a b d x f := by
    apply (hφ a d).injective
    exact ((φ.app a d).apply_inverse (hφ a d) ((Q.right d).actR a b x f)).trans
      ((φ.natural_right a b d (((φ.app b d).inverse (hφ b d)).f x) f).trans
        (congrArg (fun z => (Q.right d).actR a b z f)
          ((φ.app b d).apply_inverse (hφ b d) x))).symm
  natural_left c d e g x := by
    apply (hφ c e).injective
    exact ((φ.app c e).apply_inverse (hφ c e) ((Q.left c).actL d e g x)).trans
      ((φ.natural_left c d e g (((φ.app c d).inverse (hφ c d)).f x)).trans
        (congrArg ((Q.left c).actL d e g)
          ((φ.app c d).apply_inverse (hφ c d) x))).symm

/-- The inverse-direction dg associator, with both exterior naturality laws. -/
noncomputable def associatorInvHom (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) : Hom (P.tensor (Q.tensor R)) ((P.tensor Q).tensor R) where
  app := barAssocInv P Q R
  natural_right a b f x h := by
    change (barAssocInv P Q R a f).f
      (TensorProduct.lift (P.barActR ((Q.tensor R).right f) a b) (x ⊗ₜ h)) =
      TensorProduct.lift ((P.tensor Q).barActR (R.right f) a b)
        ((barAssocInv P Q R b f).f x ⊗ₜ h)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact BarReassociate.assocV_right P Q R a b h f x
  natural_left c f f' g x := by
    change (barAssocInv P Q R c f').f
      (TensorProduct.lift (P.barActL (Q.tensor R) c f f') (g ⊗ₜ x)) =
      TensorProduct.lift ((P.tensor Q).barActL R c f f')
        (g ⊗ₜ (barAssocInv P Q R c f).f x)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact BarReassociate.assocV_left P Q R c f f' g x

/-- The dg bar associator as an actual strict bimodule map (F l.214-216, 662-690). -/
noncomputable def associatorHom (P : Bimodule C D) (Q : Bimodule D E)
    (R : Bimodule E F) : Hom ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) :=
  (associatorInvHom P Q R).inverse fun c f =>
    ⟨BarReassociate.assocV_injective P Q R c f,
      BarReassociate.assocV_surjective P Q R c f⟩

/-- The associator and its inverse cancel as strict bimodule maps. -/
theorem associatorHom_inv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F) :
    (associatorHom P Q R).comp (associatorInvHom P Q R) = Hom.id (P.tensor (Q.tensor R)) :=
  Hom.ext fun c f x => (barAssocInv P Q R c f).inverse_apply
    ⟨BarReassociate.assocV_injective P Q R c f,
      BarReassociate.assocV_surjective P Q R c f⟩ x

/-- The second cancellation law for the dg associator. -/
theorem associatorInvHom_inv (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F) :
    (associatorInvHom P Q R).comp (associatorHom P Q R) = Hom.id ((P.tensor Q).tensor R) :=
  Hom.ext fun c f x => (barAssocInv P Q R c f).apply_inverse
    ⟨BarReassociate.assocV_injective P Q R c f,
      BarReassociate.assocV_surjective P Q R c f⟩ x

/-- The packaged associator is an objectwise quasi-isomorphism. -/
theorem associatorHom_quasiIso (P : Bimodule C D) (Q : Bimodule D E) (R : Bimodule E F)
    (c : C.Obj) (f : F.Obj) : ((associatorHom P Q R).app c f).QuasiIso :=
  barAssoc_quasiIso P Q R c f

end ExoticS4.Strict.Bimodule
