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

open TensorProduct DirectSum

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

/-- Cycles of the graded cohomology bar at a single length. Its layers have zero
internal differential, so only the outgoing face differential matters (F l.3017–3021). -/
noncomputable def gradedBarCycles (M : D.RightModule) (L : D.LeftModule) :
    (n : ℕ) → Submodule K (barLayer M.cohomology L.cohomology n).V
  | 0 => ⊤
  | n + 1 => LinearMap.ker (barOuter M.cohomology L.cohomology n)

/-- The length-`n` cohomology of the field bar of the graded modules over the
graded cohomology category (F l.3019–3022). -/
noncomputable abbrev gradedBarHomology (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :=
  gradedBarCycles M L n ⧸
    (LinearMap.range (barOuter M.cohomology L.cohomology n)).comap
      (gradedBarCycles M L n).subtype

private theorem barLayerCohomology_face (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (x : (barLayer M.cohomology L.cohomology (n + 1)).V) :
    barLayerCohomology M L n (barOuter M.cohomology L.cohomology n x) =
      barPageOneD M L n (barLayerCohomology M L (n + 1) x) :=
  LinearMap.congr_fun (barLayerCohomology_faces M L n) x

private theorem barLayerCohomology_mem_cycles (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (x : (barLayer M.cohomology L.cohomology n).V) :
    barLayerCohomology M L n x ∈ barPageOneCycles M L n ↔ x ∈ gradedBarCycles M L n := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n =>
    simpa only [barPageOneCycles, gradedBarCycles, LinearMap.mem_ker,
      ← barLayerCohomology_face M L n x] using
      (barLayerCohomology M L n).map_eq_zero_iff (x := barOuter M.cohomology L.cohomology n x)

/-- On cycles, the first-page Künneth comparison is still an equivalence
(F l.3017–3021). -/
noncomputable def gradedBarCyclesEquiv (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    gradedBarCycles M L n ≃ₗ[K] barPageOneCycles M L n :=
  (barLayerCohomology M L n).ofSubmodules _ _ (by
    exact Submodule.ext fun ξ => by
      simpa only [Submodule.mem_map_equiv, LinearEquiv.apply_symm_apply] using
        (barLayerCohomology_mem_cycles M L n ((barLayerCohomology M L n).symm ξ)).symm)

private theorem barLayerCohomology_mem_range (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (x : (barLayer M.cohomology L.cohomology n).V) :
    barLayerCohomology M L n x ∈ LinearMap.range (barPageOneD M L n) ↔
      x ∈ LinearMap.range (barOuter M.cohomology L.cohomology n) :=
  ⟨fun ⟨y, hy⟩ =>
    ⟨(barLayerCohomology M L (n + 1)).symm y,
      (barLayerCohomology M L n).injective
        ((barLayerCohomology_face M L n _).trans
          ((congrArg (barPageOneD M L n)
            ((barLayerCohomology M L (n + 1)).apply_symm_apply y)).trans hy))⟩,
    fun ⟨y, hy⟩ => ⟨barLayerCohomology M L (n + 1) y,
      (barLayerCohomology_face M L n y).symm.trans (congrArg (barLayerCohomology M L n) hy)⟩⟩

/-- The second length page is the homology at each length of the ground-field
bar on cohomology (F l.3017–3022, X l.2063–2068). -/
noncomputable def gradedBarHomologyEquiv (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    gradedBarHomology M L n ≃ₗ[K] barPageTwo M L n :=
  Submodule.Quotient.equiv _ _ (gradedBarCyclesEquiv M L n) (by
    exact Submodule.ext fun ξ => by
      simpa only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.coe_subtype,
        gradedBarCyclesEquiv, LinearEquiv.ofSubmodules_symm_apply, LinearEquiv.apply_symm_apply]
        using (barLayerCohomology_mem_range M L n ((barLayerCohomology M L n).symm ξ.val)).symm)

section GradedTotal

variable (M : D.RightModule) (L : D.LeftModule)

local notation "G" => barTensor M.cohomology L.cohomology
local notation "Gproj" => barLayerProj M.cohomology L.cohomology
local notation "Gincl" => barLayerIncl M.cohomology L.cohomology
local notation "Gface" => barOuter M.cohomology L.cohomology

/-- The entire differential of the graded cohomology bar lowers length by one
(F l.3017–3021). In particular each component of a total cycle is a face cycle. -/
theorem gradedBar_proj_d (n : ℕ) (x : (G).V) : Gproj n ((G).d x) = Gface n (Gproj (n + 1) x) :=
  LinearMap.congr_fun (show Gproj n ∘ₗ (G).d = Gface n ∘ₗ Gproj (n + 1) from
    DirectSum.linearMap_ext K (fun i => LinearMap.ext fun z => by
      change Gproj n ((G).d (Gincl i z)) = Gface n (Gproj (n + 1) (Gincl i z))
      cases i with
      | zero =>
        simp only [barTensor_d_layerIncl_zero, barLayer_cohomology_d,
          LinearMap.zero_apply, map_zero, barLayerProj_incl_ne _ _ ((Nat.succ_ne_zero n).symm)]
      | succ i =>
        simp only [barTensor_d_layerIncl_succ, barLayer_cohomology_d,
          LinearMap.zero_apply, map_zero, zero_add]
        by_cases h : i = n
        · subst i
          simp only [barLayerProj_incl]
        · simp only [barLayerProj_incl_ne _ _ h, barLayerProj_incl_ne _ _
            (Nat.succ_ne_succ_iff.mpr h), map_zero])) x

private theorem gradedBar_proj_cycle (n : ℕ) (x : (G).cocycles) :
    Gproj n x.val ∈ gradedBarCycles M L n :=
  match n with
  | 0 => Submodule.mem_top
  | n + 1 => (gradedBar_proj_d M L n x.val).symm.trans
      ((congrArg (Gproj n) x.property).trans (map_zero _))

/-- Projection of total graded-bar cohomology to its length summand. The face
of a length-`n + 1` chain gives the entire projected boundary (F l.3017–3021). -/
noncomputable def gradedBarHomologyProj (n : ℕ) : (G).H →ₗ[K] gradedBarHomology M L n :=
  Submodule.mapQ _ _
    ((Gproj n).restrict (p := (G).cocycles) (q := gradedBarCycles M L n)
      (fun x hx => by exact gradedBar_proj_cycle M L n ⟨x, hx⟩))
    (fun x ⟨y, hy⟩ => ⟨Gproj (n + 1) y, (gradedBar_proj_d M L n y).symm.trans
      (congrArg (Gproj n) hy)⟩)

private theorem gradedBar_incl_cycle (n : ℕ) (x : gradedBarCycles M L n) :
    (G).d (Gincl n x.val) = 0 :=
  match n with
  | 0 => by simp only [barTensor_d_layerIncl_zero, barLayer_cohomology_d,
      LinearMap.zero_apply, map_zero]
  | n + 1 => by simpa only [barTensor_d_layerIncl_succ, barLayer_cohomology_d,
      LinearMap.zero_apply, map_zero, zero_add] using
        (congrArg (Gincl n) (show Gface n x.val = 0 from x.property)).trans (map_zero _)

/-- Inclusion of an individual length into the graded-bar pairing.
A face cycle includes as a total cycle and every face boundary includes as a
total boundary (F l.3017–3021). -/
noncomputable def gradedBarHomologyIncl (n : ℕ) : gradedBarHomology M L n →ₗ[K] (G).H :=
  Submodule.mapQ _ _
    ((Gincl n).restrict (p := gradedBarCycles M L n) (q := (G).cocycles)
      (fun x hx => by exact gradedBar_incl_cycle M L n ⟨x, hx⟩))
    (fun x ⟨y, hy⟩ => ⟨Gincl (n + 1) y, by
      simp only [barTensor_d_layerIncl_succ, barLayer_cohomology_d, LinearMap.zero_apply,
        map_zero, zero_add, show Gface n y = x.val from hy, LinearMap.restrict_apply,
        Submodule.coe_subtype]⟩)


/-- Assemble the length summands of the graded pairing (F l.3017–3022). -/
noncomputable def gradedBarTotalMap :
    (⨁ n, gradedBarHomology M L n) →ₗ[K] (G).H :=
  DirectSum.toModule K ℕ (G).H (gradedBarHomologyIncl M L)

private theorem gradedBarTotalMap_proj (n : ℕ) :
    gradedBarHomologyProj M L n ∘ₗ gradedBarTotalMap M L =
      DirectSum.component K ℕ (gradedBarHomology M L) n :=
  DirectSum.linearMap_ext K fun i => LinearMap.ext fun ξ =>
    Submodule.Quotient.induction_on _ ξ fun x => by
      change gradedBarHomologyProj M L n
        (gradedBarTotalMap M L (DirectSum.lof K ℕ (gradedBarHomology M L) i
          (Submodule.Quotient.mk x))) = _
      rw [gradedBarTotalMap, DirectSum.toModule_lof, LinearMap.comp_apply]
      by_cases hi : i = n
      · subst i
        rw [DirectSum.component.lof_self]
        apply congrArg (Submodule.Quotient.mk)
        apply Subtype.ext
        exact barLayerProj_incl M.cohomology L.cohomology n x.val
      · rw [DirectSum.component.of, dite_eq_right hi]
        exact Submodule.Quotient.mk_eq_zero _ |>.mpr (by
          change Gproj n (Gincl i x.val) ∈ LinearMap.range (Gface n)
          rw [barLayerProj_incl_ne M.cohomology L.cohomology hi]
          exact zero_mem _)


open Classical in
/-- The cohomology of the full graded pairing is the direct sum by bar length.
This uses direct-sum totalization for the chain representatives
(F l.3017–3022, X l.2063–2068). -/
noncomputable def gradedBarTotalEquiv :
    (⨁ n, gradedBarHomology M L n) ≃ₗ[K] (G).H :=
  LinearEquiv.ofBijective (gradedBarTotalMap M L) (by
    constructor
    · intro x y h
      exact DirectSum.ext_component K fun n =>
        (LinearMap.congr_fun (gradedBarTotalMap_proj M L n) x).symm.trans
          ((congrArg (gradedBarHomologyProj M L n) h).trans
            (LinearMap.congr_fun (gradedBarTotalMap_proj M L n) y))
    · intro ξ
      obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
      let z (n : ℕ) : gradedBarCycles M L n :=
        ⟨Gproj n x, gradedBar_proj_cycle M L n ⟨x, hx⟩⟩
      refine ⟨∑ n ∈ x.support, DirectSum.lof K ℕ (gradedBarHomology M L) n
        (Submodule.Quotient.mk (z n)), ?_⟩
      simp only [map_sum, gradedBarTotalMap, DirectSum.toModule_lof]
      change (∑ n ∈ x.support, (Submodule.mkQ _ : (G).cocycles →ₗ[K] _)
        ⟨Gincl n (z n).val, _⟩) = _
      rw [← map_sum]
      apply congrArg (Submodule.mkQ _)
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact DirectSum.sum_support_of x)

/-- The length summand of the second page maps into the total graded pairing
by the Künneth comparison (F l.3017–3022). -/
noncomputable def barPageTwoToGradedPairing (n : ℕ) : barPageTwo M L n →ₗ[K] (G).H :=
  gradedBarHomologyIncl M L n ∘ₗ (gradedBarHomologyEquiv M L n).symm.toLinearMap

/-- A second-page class vanishes if its image in the graded pairing vanishes
(F l.3017–3022). -/
theorem barPageTwoToGradedPairing_injective (n : ℕ) :
    Function.Injective (barPageTwoToGradedPairing M L n) :=
  (show Function.Injective (gradedBarHomologyIncl M L n) from
    (show Function.LeftInverse (gradedBarHomologyProj M L n)
      (gradedBarHomologyIncl M L n) from fun x => by
        simpa only [LinearMap.comp_apply, gradedBarTotalMap, DirectSum.toModule_lof,
          DirectSum.component.lof_self] using
          LinearMap.congr_fun (gradedBarTotalMap_proj M L n)
            (DirectSum.lof K ℕ (gradedBarHomology M L) n x)).injective).comp
    (gradedBarHomologyEquiv M L n).symm.injective


/-- The additive structures on the second-page quotients, collected by length. -/
noncomputable local instance : ∀ n, AddCommMonoid (barPageTwo M L n) := fun _ => inferInstance
/-- The ground-field module structures on the second-page quotients, collected by length. -/
noncomputable local instance : ∀ n, Module K (barPageTwo M L n) := fun _ => inferInstance

/-- After summing lengths, the second page of the ground-field bar is the
derived ground-field pairing of the graded cohomology modules
(F l.3017–3022, X l.2063–2068). -/
noncomputable def barPageTwoEquivGradedPairing :
    DirectSum ℕ (barPageTwo M L) ≃ₗ[K] (G).H :=
  (DirectSum.congrLinearEquiv (fun n => (gradedBarHomologyEquiv M L n).symm)).trans
    (gradedBarTotalEquiv M L)

/-- Use support vanishing in the graded pairing itself to descend to the
original bar (F l.3039–3048, X l.2062–2072). Each exterior lift must induce the
given action on total cohomology and on the matched length summands. -/
theorem bar_notMem_support_of_gradedPairing
    {S : Type*} [CommRing S] [Module S (barTensor M L).H] [Module S (G).H]
    (p : PrimeSpectrum S) (lift : S → (barTensor M L).V →ₗ[K] (barTensor M L).V)
    (hLength : ∀ s, PreservesLengthLinear M L (lift s))
    (hComm : ∀ s x, lift s ((barTensor M L).d x) = (barTensor M L).d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hGraded : ∀ s n ξ, barPageTwoToGradedPairing M L n
      (barPageTwoMap M L (lift s) (hLength s) (hComm s) n ξ) =
        s • barPageTwoToGradedPairing M L n ξ)
    (hSupport : p ∉ Module.support S (G).H) : p ∉ Module.support S (barTensor M L).H := by
  apply bar_notMem_support_of_second_page M L p
  rintro n _ ⟨⟨x, hz⟩, hx, rfl⟩
  let ξ := barPageTwoClass M L n (barPageOneTop M L n x hx hz)
  let i := barPageTwoToGradedPairing M L n
  obtain ⟨s, hs, hkill⟩ := Module.notMem_support_iff'.mp hSupport (i ξ)
  have hx' := hLength s n x hx
  have hz' := GComplex.map_closed_of_comm (lift s) (hComm s) hz
  have hξ := barPageTwoToGradedPairing_injective M L n
    ((hGraded s n ξ).trans (hkill.trans (map_zero i).symm))
  exact ⟨s, hs, lift s x, hz',
    (GComplex.mapTotalH_cls (lift s) (hComm s) x hz).symm.trans (hTotal s _), hx',
    (barPageTwoClass_zero_iff_exists_boundary M L n hx' hz').mp
      ((barPageTwoMap_top M L (lift s) (hLength s) (hComm s) n x hx hz).symm.trans hξ)⟩

end GradedTotal

end DGCat

end ExoticS4
