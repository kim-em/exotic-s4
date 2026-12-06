module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-!
# Signed faces on the first bar page

The internal-cohomology comparison identifies the first differential with the
signed bar of the cohomology category (F l.3017–3021).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {K : Type} [Field K] {D : DGCat K}

namespace DGCat

set_option backward.isDefEq.respectTransparency false

private theorem closed_sgn (A : GComplex K) {x : A.V} (hx : A.d x = 0) :
    A.d (A.sgn x) = 0 :=
  (A.d_sgn x).trans (by rw [hx, map_zero, neg_zero])

private theorem barGen_closed (W : D.Obj → GComplex K) (a b : D.Obj)
    {f : (D.Hom b a).V} {z : (W b).V} (hf : (D.Hom b a).d f = 0) (hz : (W b).d z = 0) :
    (barStep D W a).d (barGen D W a b f z) = 0 := by
  simp only [barStep_d_gen, hf, hz, map_zero, LinearMap.zero_apply, neg_zero, sub_zero]

private theorem layerGen_closed (M : D.RightModule) (W : D.Obj → GComplex K) (a : D.Obj)
    {m : (M.obj a).V} {z : (W a).V} (hm : (M.obj a).d m = 0) (hz : (W a).d z = 0) :
    (layerW M W).d (layerGen M W a m z) = 0 := by
  simp only [layerW_d_gen, hm, hz, map_zero, LinearMap.zero_apply, zero_add]

private theorem cls_congr_sub (A : GComplex K) {x y z : A.V}
    (hx : A.d x = 0) (hy : A.d y = 0) (hz : A.d z = 0) (h : z = x - y) :
    A.cls z hz = A.cls x hx - A.cls y hy :=
  (A.cls_congr hz (show A.d (x - y) = 0 by simp only [map_sub, hx, hy, sub_self]) h).trans
    (map_sub (Submodule.mkQ _) (⟨x, hx⟩ : A.cocycles) ⟨y, hy⟩)

private theorem barTCohomology_symm_gen (L : D.LeftModule) (n : ℕ) (a b : D.Obj)
    (f : (D.Hom b a).V) (hf : (D.Hom b a).d f = 0)
    (z : (barT L n b).V) (hz : (barT L n b).d z = 0) :
    (barTCohomology L (n + 1) a).symm
        ((barT L (n + 1) a).cls (barGen D (barT L n) a b f z)
          (barGen_closed (barT L n) a b hf hz)) =
      barGen D.cohomologyCategory (barT L.cohomology n) a b ((D.Hom b a).cls f hf)
        ((barTCohomology L n b).symm ((barT L n b).cls z hz)) :=
  (LinearEquiv.symm_apply_eq _).mpr (barTCohomology_gen L n a b f hf z hz).symm

private theorem barFace_closed (L : D.LeftModule) (n : ℕ) (a : D.Obj)
    {z : (barT L (n + 1) a).V} (hz : (barT L (n + 1) a).d z = 0) :
    (barT L n a).d (barFace L n a z) = 0 :=
  (barFace_anti L n a z).trans (by rw [hz, map_zero, neg_zero])

private noncomputable def barFaceH (L : D.LeftModule) (n : ℕ) (a : D.Obj) :
    (barT L (n + 1) a).H →ₗ[K] (barT L n a).H :=
  Submodule.mapQ _ _
    ((barFace L n a).restrict (p := (barT L (n + 1) a).cocycles)
      (q := (barT L n a).cocycles) (fun _ hz => barFace_closed L n a hz))
    (by
      rintro ⟨x, hx⟩ ⟨u, hu⟩
      exact ⟨-barFace L n a u, by
        simp only [map_neg, barFace_anti, neg_neg]
        exact congrArg (barFace L n a) hu⟩)

private theorem barFaceH_cls (L : D.LeftModule) (n : ℕ) (a : D.Obj)
    (z : (barT L (n + 1) a).V) (hz : (barT L (n + 1) a).d z = 0) :
    barFaceH L n a ((barT L (n + 1) a).cls z hz) =
      (barT L n a).cls (barFace L n a z) (barFace_closed L n a hz) :=
  rfl

private theorem exists_symm_cls {A : GComplex K} {V : Type}
    [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] A.H) (z : V) :
    ∃ (w : A.V) (hw : A.d w = 0), e.symm (A.cls w hw) = z :=
  (A.exists_cls (e z)).imp fun _ ⟨hw, h⟩ =>
    ⟨hw, (congrArg e.symm h).trans (e.symm_apply_apply z)⟩

private theorem barFace_succ_word (L : D.LeftModule) (n : ℕ) (a b c : D.Obj)
    (f : (D.Hom b a).V) (g : (D.Hom c b).V) (z : (barT L n c).V) :
    barFace L (n + 1) a
        (barGen D (barT L (n + 1)) a b f (barGen D (barT L n) b c g z)) =
      barGen D (barT L n) a c (D.compL c b a ((D.Hom b a).sgn f) g) z -
        barGen D (barT L n) a b ((D.Hom b a).sgn f)
          (barFace L n b (barGen D (barT L n) b c g z)) :=
  (barFaceStep_gen (barT L n) (barFace L n) a b f _).trans
    (congrArg (· - _) (barMulL_gen (barT L n) a b c f g z))

set_option maxHeartbeats 1000000 in
-- Comparing nested generators unfolds the two suspended tensor layers.
private theorem barFaceCohomology_comp (L : D.LeftModule) (n : ℕ) : ∀ (a : D.Obj),
    barFace L.cohomology n a =
      (barTCohomology L n a).symm.toLinearMap ∘ₗ barFaceH L n a ∘ₗ
        (barTCohomology L (n + 1) a).toLinearMap := by
  induction n with
  | zero =>
    intro a
    apply barStep_ext
    intro b f z
    rcases GComplex.exists_cls (A := D.Hom b a) f with ⟨f, hf, rfl⟩
    rcases GComplex.exists_cls (A := L.obj b) z with ⟨z, hz, rfl⟩
    change barFaceZero L.cohomology a
      (barGen D.cohomologyCategory L.cohomology.obj a b ((D.Hom b a).cls f hf)
        ((L.obj b).cls z hz)) = _
    exact (barFaceZero_gen L.cohomology a b _ _).trans
      (((L.act b a).cohomologyTensor_cls hf hz).trans
        ((GComplex.cls_congr _ _ _ (barFaceZero_gen L a b f z).symm).trans
          ((barFaceH_cls L 0 a _ (barGen_closed L.obj a b hf hz)).symm.trans
            (congrArg (barFaceH L 0 a) (barTCohomology_gen L 0 a b f hf z hz).symm))))
  | succ n ih =>
    refine fun a => barStep_ext₂ (W := barT L.cohomology n) (c := a) fun b c f g z => ?_
    rcases And.intro (GComplex.exists_cls (A := D.Hom b a) f)
      (And.intro (GComplex.exists_cls (A := D.Hom c b) g)
        (exists_symm_cls (barTCohomology L n c) z)) with
      ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩, ⟨z, hz, rfl⟩⟩
    exact
      let W := barT L n
      let W' := barT L.cohomology n
      let t := barGen D W b c g z
      let ht := barGen_closed W b c hg hz
      let x := barGen D (barT L (n + 1)) a b f t
      let hx := barGen_closed (barT L (n + 1)) a b hf ht
      let ζ := (barTCohomology L n c).symm ((W c).cls z hz)
      let γ := (D.Hom c b).cls g hg
      let φ := (D.Hom b a).cls f hf
      let t' := barGen D.cohomologyCategory W' b c γ ζ
      let x' := barGen D.cohomologyCategory (barT L.cohomology (n + 1)) a b φ t'
      let htc : barTCohomology L (n + 1) b t' = (barT L (n + 1) b).cls t ht :=
        barTCohomology_gen L n b c g hg z hz
      let hxc : barTCohomology L (n + 2) a x' = (barT L (n + 2) a).cls x hx :=
        (congrArg (fun u => barTCohomology L (n + 2) a
          (barGen D.cohomologyCategory (barT L.cohomology (n + 1)) a b φ u))
          (barTCohomology_symm_gen L n b c g hg z hz).symm).trans
            (barTCohomology_gen L (n + 1) a b f hf t ht)
      let sf := (D.Hom b a).sgn f
      let hsf := closed_sgn (D.Hom b a) hf
      let ss : (D.cohomologyCategory.Hom b a).sgn φ = (D.Hom b a).cls sf hsf :=
        (D.Hom b a).cohomologySign_cls f hf
      let fg := D.compL c b a sf g
      let hfg : (D.Hom c a).d fg = 0 :=
        (D.comp c b a).map_closed (GComplex.tensor_closed hsf hg)
      let hcomp : D.cohomologyCategory.compL c b a
          ((D.cohomologyCategory.Hom b a).sgn φ) γ = (D.Hom c a).cls fg hfg :=
        (congrArg (fun v => D.cohomologyCategory.compL c b a v γ) ss).trans
          ((D.comp c b a).cohomologyTensor_cls hsf hg)
      let bt := barFace L n b t
      let hbt := barFace_closed L n b ht
      let e := (barTCohomology L (n + 1) a).symm
      let htail : barFace L.cohomology n b t' =
          (barTCohomology L n b).symm ((W b).cls bt hbt) :=
        (LinearMap.congr_fun (ih b) t').trans
          (congrArg (barTCohomology L n b).symm
            ((congrArg (barFaceH L n b) htc).trans (barFaceH_cls L n b t ht)))
      let u := barGen D W a c fg z
      let hu := barGen_closed W a c hfg hz
      let v := barGen D W a b sf bt
      let hv := barGen_closed W a b hsf hbt
      calc
        barFace L.cohomology (n + 1) a x' =
            barGen D.cohomologyCategory W' a c ((D.Hom c a).cls fg hfg) ζ -
              barGen D.cohomologyCategory W' a b ((D.Hom b a).cls sf hsf)
                ((barTCohomology L n b).symm ((W b).cls bt hbt)) :=
          (barFace_succ_word L.cohomology n a b c φ γ ζ).trans
            (congrArg₂ (· - ·) (congrArg (fun y => barGen D.cohomologyCategory W' a c y ζ) hcomp)
              (congrArg₂ (fun y u => barGen D.cohomologyCategory W' a b y u) ss htail))
        _ = e ((barT L (n + 1) a).cls u hu) - e ((barT L (n + 1) a).cls v hv) :=
          congrArg₂ (· - ·) (barTCohomology_symm_gen L n a c fg hfg z hz).symm
            (barTCohomology_symm_gen L n a b sf hsf bt hbt).symm
        _ = e (barFaceH L (n + 1) a ((barT L (n + 2) a).cls x hx)) :=
          (map_sub e _ _).symm.trans (congrArg e
            ((cls_congr_sub (barT L (n + 1) a) hu hv (barFace_closed L (n + 1) a hx)
              (barFace_succ_word L n a b c f g z)).symm.trans
                (barFaceH_cls L (n + 1) a x hx).symm))
        _ = e (barFaceH L (n + 1) a (barTCohomology L (n + 2) a x')) :=
          congrArg (e ∘ barFaceH L (n + 1) a) hxc.symm

private theorem barFaceCohomology_cls (L : D.LeftModule) (n : ℕ) (a : D.Obj)
    (t : (barT L (n + 1) a).V) (ht : (barT L (n + 1) a).d t = 0) :
    barFace L.cohomology n a
        ((barTCohomology L (n + 1) a).symm ((barT L (n + 1) a).cls t ht)) =
      (barTCohomology L n a).symm
        ((barT L n a).cls (barFace L n a t) (barFace_closed L n a ht)) :=
  (LinearMap.congr_fun (barFaceCohomology_comp L n a) _).trans
    ((congrArg ((barTCohomology L n a).symm ∘ barFaceH L n a)
      (LinearEquiv.apply_symm_apply _ _)).trans
        (congrArg (barTCohomology L n a).symm (barFaceH_cls L n a t ht)))

private theorem barOuter_word (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (a b : D.Obj) (m : (M.obj a).V) (f : (D.Hom b a).V) (z : (barT L n b).V) :
    barOuter M L n (layerGen M (barT L (n + 1)) a m (barGen D (barT L n) a b f z)) =
      layerGen M (barT L n) a ((M.obj a).sgn m) (barFace L n a (barGen D (barT L n) a b f z)) -
        layerGen M (barT L n) b (M.actR b a ((M.obj a).sgn m) f) z :=
  (barOuterW_gen M (barT L n) (barFace L n) a m _).trans
    (congrArg (_ - ·) (barActRightL_gen M (barT L n) a b m f z))

set_option maxHeartbeats 1000000 in
-- Comparing both cap terms unfolds the cohomology modules and their tensor layers.
/-- The Künneth equivalences carry the signed faces on graded cohomology to the
first-page differential of the original bar (F l.3017–3021). -/
theorem barLayerCohomology_faces (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    (barLayerCohomology M L n).toLinearMap ∘ₗ barOuter M.cohomology L.cohomology n =
      barPageOneD M L n ∘ₗ (barLayerCohomology M L (n + 1)).toLinearMap := by
  refine layerW_ext₂ (W := barT L.cohomology n) fun a b m f z => ?_
  rcases And.intro (GComplex.exists_cls (A := M.obj a) m)
    (And.intro (GComplex.exists_cls (A := D.Hom b a) f)
      (exists_symm_cls (barTCohomology L n b) z)) with
    ⟨⟨m, hm, rfl⟩, ⟨f, hf, rfl⟩, ⟨z, hz, rfl⟩⟩
  exact
    let W := barT L n
    let W' := barT L.cohomology n
    let t := barGen D W a b f z
    let ht := barGen_closed W a b hf hz
    let x := layerGen M (barT L (n + 1)) a m t
    let hx := layerGen_closed M (barT L (n + 1)) a hm ht
    let μ := (M.obj a).cls m hm
    let φ := (D.Hom b a).cls f hf
    let ζ := (barTCohomology L n b).symm ((W b).cls z hz)
    let t' := barGen D.cohomologyCategory W' a b φ ζ
    let x' := layerGen M.cohomology (barT L.cohomology (n + 1)) a μ t'
    let hxc : barLayerCohomology M L (n + 1) x' = (barLayer M L (n + 1)).cls x hx :=
      (congrArg (fun u => barLayerCohomology M L (n + 1)
        (layerGen M.cohomology (barT L.cohomology (n + 1)) a μ u))
        (barTCohomology_symm_gen L n a b f hf z hz).symm).trans
          (barLayerCohomology_gen M L (n + 1) a m hm t ht)
    let sm := (M.obj a).sgn m
    let hsm := closed_sgn (M.obj a) hm
    let hs : (M.cohomology.obj a).sgn μ = (M.obj a).cls sm hsm :=
      (M.obj a).cohomologySign_cls m hm
    let mf := M.actR b a sm f
    let hmf : (M.obj b).d mf = 0 := (M.act b a).map_closed (GComplex.tensor_closed hsm hf)
    let hact : M.cohomology.actR b a ((M.cohomology.obj a).sgn μ) φ = (M.obj b).cls mf hmf :=
      (congrArg (fun y => M.cohomology.actR b a y φ) hs).trans
        ((M.act b a).cohomologyTensor_cls hsm hf)
    let bt := barFace L n a t
    let hbt := barFace_closed L n a ht
    let htail : barFace L.cohomology n a t' =
        (barTCohomology L n a).symm ((W a).cls bt hbt) :=
      (congrArg (barFace L.cohomology n a) (barTCohomology_symm_gen L n a b f hf z hz).symm).trans
        (barFaceCohomology_cls L n a t ht)
    let u := layerGen M W a sm bt
    let hu := layerGen_closed M W a hsm hbt
    let v := layerGen M W b mf z
    let hv := layerGen_closed M W b hmf hz
    let e := barLayerCohomology M L n
    calc
      e (barOuter M.cohomology L.cohomology n x') =
          e (layerGen M.cohomology W' a ((M.obj a).cls sm hsm)
            ((barTCohomology L n a).symm ((W a).cls bt hbt))) -
          e (layerGen M.cohomology W' b ((M.obj b).cls mf hmf) ζ) :=
        (congrArg e ((barOuter_word M.cohomology L.cohomology n a b μ φ ζ).trans
          (congrArg₂ (· - ·) (congrArg₂ (fun y w => layerGen M.cohomology W' a y w) hs htail)
            (congrArg (fun y => layerGen M.cohomology W' b y ζ) hact)))).trans (map_sub e _ _)
      _ = (barLayer M L n).cls u hu - (barLayer M L n).cls v hv :=
        congrArg₂ (· - ·) (barLayerCohomology_gen M L n a sm hsm bt hbt)
          (barLayerCohomology_gen M L n b mf hmf z hz)
      _ = barPageOneD M L n ((barLayer M L (n + 1)).cls x hx) :=
        (cls_congr_sub (barLayer M L n) hu hv (barOuter_closed M L n hx)
          (barOuter_word M L n a b m f z)).symm.trans (barPageOneD_cls M L n x hx).symm
      _ = barPageOneD M L n (barLayerCohomology M L (n + 1) x') :=
        congrArg (barPageOneD M L n) hxc.symm

end DGCat

end ExoticS4
