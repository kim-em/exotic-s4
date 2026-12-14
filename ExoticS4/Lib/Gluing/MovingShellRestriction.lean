module

public import ExoticS4.Lib.Annular.MovingPolarExterior
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import ExoticS4.Lib.Gluing.ExteriorSubstitutionLevels
public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Moving radial collars and restrictions to cut levels

This is the relative shell comparison in one input collar, inside a retained
positive parent. The collar is expressed in the moving input's polar coordinates.
The direction sphere is retained at radius zero. On the complement of the support
of the radial deformation, the same parametrized strands give the cuts before and
after transport (F 382–398, 427–435, 830–854).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.BlownUpShell

open CategoryTheory Set TauCeti
open scoped ContDiff Topology

variable {P A : Type} [TopologicalSpace P] [TopologicalSpace A]
  {a c b L : ℝ} (hac : a < c) (hcb : c < b) (hbL : b ≤ L) (d : C(P, Icc 0 a))

/-- The truncated collar of the moving input, with the exceptional sphere in
fibres where the remaining radius is zero (F 388–398). -/
abbrev MovingShell (d : C(P, Icc 0 a)) (L : ℝ) :=
  {z : P × ℝ // (z.2 : ℝ) ∈ Icc (d z.1 : ℝ) L}

/-- Move the input wall over the prescribed parameter. The inverse is jointly
continuous in the moving radius and keeps the parameter (F 388–398). -/
def movingRadiusHomeomorph : P × Icc a L ≃ₜ MovingShell d L := by
  let H := productShellHomeomorph hac.le hcb hbL
  let toShell (x : P × Icc a L) : MovingShell d L := ⟨(x.1, (H (d x.1, x.2)).val.2),
    (H (d x.1, x.2)).property.2⟩
  let radius (y : MovingShell d L) :=
    H.symm ⟨(d y.val.1, y.val.2), (d y.val.1).property, y.property⟩
  have hparam (y : MovingShell d L) : (radius y).1 = d y.val.1 := by
    apply Subtype.ext
    exact congrArg (fun z => z.val.1) (H.apply_symm_apply
      ⟨(d y.val.1, y.val.2), (d y.val.1).property, y.property⟩)
  refine
    { toFun := toShell
      invFun := fun y => (y.val.1, (radius y).2)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    refine Prod.ext rfl ?_
    change (H.symm (H (d x.1, x.2))).2 = x.2
    exact congrArg Prod.snd (H.symm_apply_apply (d x.1, x.2))
  · intro y
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (H (d y.val.1, (radius y).2)).val.2 = y.val.2
    rw [← hparam y]
    exact congrArg (fun z => z.val.2) (H.apply_symm_apply
      ⟨(d y.val.1, y.val.2), (d y.val.1).property, y.property⟩)
  · exact (continuous_fst.prodMk (continuous_snd.comp (continuous_subtypeVal.comp
      (H.continuous.comp ((d.continuous.comp continuous_fst).prodMk continuous_snd))))).subtype_mk _
  · have hy := continuous_fst.comp (continuous_subtypeVal (p := fun z : P × ℝ =>
        z.2 ∈ Icc (d z.1 : ℝ) L))
    exact hy.prodMk (continuous_snd.comp (H.symm.continuous.comp
      (((continuous_subtypeVal.comp (d.continuous.comp hy)).prodMk
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)))

/-- The polar map acts on the radius and retains the angular coordinate of
every point, including all the points of the exceptional sphere (F 388–398). -/
def movingShellHomeomorph : (P × Icc a L) × A ≃ₜ MovingShell d L × A :=
  (movingRadiusHomeomorph hac hcb hbL d).prodCongr (Homeomorph.refl A)

variable {hac hcb hbL d}

@[simp] theorem movingShellHomeomorph_parameter (x : (P × Icc a L) × A) :
    (movingShellHomeomorph hac hcb hbL d x).1.val.1 = x.1.1 := rfl

@[simp] theorem movingShellHomeomorph_angle (x : (P × Icc a L) × A) :
    (movingShellHomeomorph hac hcb hbL d x).2 = x.2 := rfl

/-- At a prescribed parameter face with the original wall, the entire
comparison is the identity in polar coordinates (F 382–398). -/
theorem movingShellHomeomorph_fixed_face (x : (P × Icc a L) × A) (hx : (d x.1.1 : ℝ) = a) :
    (movingShellHomeomorph hac hcb hbL d x).1.val.2 = x.1.2 := by
  change productMoveRadius a c b (d x.1.1) x.1.2 = x.1.2
  rw [hx, productMoveRadius_start]

/-- The original and transported exteriors have the same polar coordinates
on every retained cut and its neighborhood above the support (F 382–398). -/
theorem movingShellHomeomorph_fixed_cut (x : (P × Icc a L) × A) (hx : b ≤ (x.1.2 : ℝ)) :
    (movingShellHomeomorph hac hcb hbL d x).1.val.2 = x.1.2 :=
  productMoveRadius_outer hcb hx

/-- The same translation acts on the entire inner product germ, uniformly
in the remaining radius and down to the exceptional sphere (F 388–393). -/
theorem movingShellHomeomorph_inner (x : (P × Icc a L) × A) (hx : (x.1.2 : ℝ) ≤ c) :
    (movingShellHomeomorph hac hcb hbL d x).1.val.2 - (d x.1.1 : ℝ) = (x.1.2 : ℝ) - a := by
  change productMoveRadius a c b (d x.1.1) x.1.2 - (d x.1.1 : ℝ) = ↑x.1.2 - a
  rw [productMoveRadius_inner hcb hx]
  ring

/-- Restriction along a parameter map uses the same radial transport and
angular coordinate, in particular on every face of a parameter simplex
(F 382–398, 830–839). -/
theorem movingShellHomeomorph_restrict {Q : Type} [TopologicalSpace Q] (g : C(Q, P))
    (x : (Q × Icc a L) × A) :
    (movingShellHomeomorph hac hcb hbL (d.comp g) x).1.val.2 =
      (movingShellHomeomorph hac hcb hbL d ((g x.1.1, x.1.2), x.2)).1.val.2 := rfl

/-- Compare two remaining walls in the same product collar by identifying
each with the original wall (F 388–398, 830–839). -/
def changeShellWall (hac : a < c) (hcb : c < b) (hbL : b ≤ L) (d e : C(P, Icc 0 a)) :
    MovingShell d L × A ≃ₜ MovingShell e L × A :=
  (movingShellHomeomorph hac hcb hbL d).symm.trans (movingShellHomeomorph hac hcb hbL e)

/-- Keeping the same wall gives the identity on the entire collar (F 388–398, 830–839). -/
@[simp] theorem changeShellWall_self (x : MovingShell d L × A) :
    changeShellWall hac hcb hbL d d x = x := by
  simp [changeShellWall]

/-- Two successive changes of wall in one collar compose to the direct
change, also when an intermediate wall is exceptional (F 388–398, 830–839). -/
theorem changeShellWall_trans (e f : C(P, Icc 0 a)) (x : MovingShell d L × A) :
    changeShellWall hac hcb hbL e f (changeShellWall hac hcb hbL d e x) =
      changeShellWall hac hcb hbL d f x := by
  simp [changeShellWall]

/-- The inverse image of a closed interval between retained cuts is exactly
the same interval in the original exterior (F 427–435, 830–839). -/
theorem movingShellHomeomorph_mem_between (x : (P × Icc a L) × A) {l r : ℝ}
    (hl : b ≤ l) (hr : b ≤ r) :
    (movingShellHomeomorph hac hcb hbL d x).1.val.2 ∈ Icc l r ↔ (x.1.2 : ℝ) ∈ Icc l r := by
  have hm := strictMono_productMoveRadius (d x.1.1).property.2 hcb
  change l ≤ productMoveRadius a c b (d x.1.1) x.1.2 ∧
    productMoveRadius a c b (d x.1.1) x.1.2 ≤ r ↔ _
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hm.le_iff_le.mp ((productMoveRadius_outer hcb hl).trans_le hx),
      hm.le_iff_le.mp (hy.trans_eq (productMoveRadius_outer hcb hr).symm)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(productMoveRadius_outer hcb hl).symm.trans_le (hm.monotone hx),
      (hm.monotone hy).trans_eq (productMoveRadius_outer hcb hr)⟩

/-- Shell transport carries the prescribed parameter faces and every retained
level simultaneously. Position in the radial direction on those levels is
unchanged, and the actual angular coordinate is retained (F 382–398, 830–839). -/
def movingShellPairIso (B : Set P) (J : Set ℝ) (hJ : J ⊆ Ici b) :
    TopPair.ofSubset (X := TopCat.of ((P × Icc a L) × A))
      {x | x.1.1 ∈ B ∨ (x.1.2 : ℝ) ∈ J} ≅
    TopPair.ofSubset (X := TopCat.of (MovingShell d L × A))
      {y | y.1.val.1 ∈ B ∨ y.1.val.2 ∈ J} := by
  refine TopPair.ofSubsetIso (movingShellHomeomorph hac hcb hbL d) fun x => or_congr Iff.rfl ?_
  change (x.1.2 : ℝ) ∈ J ↔ productMoveRadius a c b (d x.1.1) x.1.2 ∈ J
  refine ⟨fun hx => (productMoveRadius_outer hcb (hJ hx)).symm ▸ hx, fun hy => ?_⟩
  let l := productMoveRadius a c b (d x.1.1) x.1.2
  have heq : productMoveRadius a c b (d x.1.1) l = l := productMoveRadius_outer hcb (hJ hy)
  exact ((strictMono_productMoveRadius (d x.1.1).property.2 hcb).injective heq.symm) ▸ hy

/-- Relative singular chains of the shell, against the prescribed parameter
faces and retained cuts, compare by an isomorphism (F 385–398, 830–839). -/
def movingShellRelativeChains (k : Type) [CommRing k] (B : Set P) (J : Set ℝ) (hJ : J ⊆ Ici b) :=
  ((TopPair.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).mapIso
    (movingShellPairIso (A := A) (hac := hac) (hcb := hcb) (hbL := hbL) (d := d) B J hJ)

/-- The middle chamber between two retained levels is mapped by the
restriction of the very same shell comparison (F 427–435, 830–839). -/
def movingShellBetween {l r : ℝ} (hl : b ≤ l) (hr : b ≤ r) :
    {x : (P × Icc a L) × A // (x.1.2 : ℝ) ∈ Icc l r} ≃ₜ
      {y : MovingShell d L × A // y.1.val.2 ∈ Icc l r} :=
  (movingShellHomeomorph hac hcb hbL d).subtype
    fun x => (movingShellHomeomorph_mem_between x hl hr).symm

/-- Transport the normal equation, collapse and whole Thom path by the inverse
shell parametrization. Evaluating all three on the middle chamber commutes
with restriction, at every Thom-path time (F 220–236, 388–398, 830–854). -/
theorem pullback_movingShellBetween {l r : ℝ} (hl : b ≤ l) (hr : b ≤ r)
    {T : ThomModel} {S : SurfaceData ((P × Icc a L) × A)} (F : FramedLift T S)
    (x : {x : (P × Icc a L) × A // (x.1.2 : ℝ) ∈ Icc l r}) :
    let e := movingShellHomeomorph (A := A) hac hcb hbL d
    let y := (movingShellBetween (hac := hac) (hcb := hcb) (hbL := hbL) (d := d) hl hr x).val
    let G := F.pullback e.symm.toContinuousMap
    (S.pullback e.symm).f y = S.f x.val ∧ G.collapse y = F.collapse x.val ∧
      ∀ v, G.path (v, y) = F.path (v, x.val) := by
  let e := movingShellHomeomorph (A := A) hac hcb hbL d
  exact ⟨congrArg S.f (e.symm_apply_apply x.val),
    congrArg F.collapse (e.symm_apply_apply x.val),
    fun v => congrArg (fun z => F.path (v, z)) (e.symm_apply_apply x.val)⟩

section Strands

open ExoticS4.Annular.MeridionalCut Filter

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {d₀ : Q → ℝ} {h : Q × ℝ → ℝ}

/-- The radial height of a parametrized strand after moving the input wall
(F 382–398). The parameter is allowed to move both the wall and the strand. -/
def transportedHeight (a c b : ℝ) (d₀ : Q → ℝ) (h : Q × ℝ → ℝ) (z : Q × ℝ) : ℝ :=
  productMoveRadius a c b (d₀ z.1) (h z)

/-- Transport gives a smooth strand height, including at parameter faces where
the wall has radius zero (F 388–398). -/
theorem contDiff_transportedHeight (hd : ContDiff ℝ ∞ d₀) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (transportedHeight a c b d₀ h) := by
  unfold transportedHeight productMoveRadius moveRadius
  fun_prop

include hcb in
/-- On any compact strand domain, the same parameter points cross a level above
the shell support and their derivatives there agree. This works for a moving
strand meeting either of two retained levels (F 382–398, 830–854). -/
theorem regularCutOn_transportedHeight_iff (hd : ContDiff ℝ ∞ d₀)
    (hdle : ∀ p, d₀ p ≤ a) (hh : ContDiff ℝ ∞ h) (K : Set ℝ) (p : Q) {l : ℝ} (hl : b < l) :
    Movie.RegularCutOn (transportedHeight a c b d₀ h)
      (strandDerivative (transportedHeight a c b d₀ h)) K p l ↔
    Movie.RegularCutOn h (strandDerivative h) K p l := by
  have hlevel (x : ℝ) : transportedHeight a c b d₀ h (p, x) = l ↔ h (p, x) = l :=
    ⟨fun he => (strictMono_productMoveRadius (hdle p) hcb).injective
      (he.trans (productMoveRadius_outer hcb hl.le).symm),
      fun he => (congrArg (productMoveRadius a c b (d₀ p)) he).trans
        (productMoveRadius_outer hcb hl.le)⟩
  have hder (x : ℝ) (hx : h (p, x) = l) :
      strandDerivative (transportedHeight a c b d₀ h) (p, x) = strandDerivative h (p, x) := by
    have hnear : (fun y => transportedHeight a c b d₀ h (p, y)) =ᶠ[𝓝 x] fun y => h (p, y) := by
      have hc : Continuous (fun y => h (p, y)) := hh.continuous.comp
        (continuous_const.prodMk continuous_id)
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hx ▸ hl))] with y hy
      exact productMoveRadius_outer hcb hy.le
    rw [strandDerivative_eq _ (contDiff_transportedHeight hd hh),
      strandDerivative_eq _ hh]
    exact hnear.fderiv_eq
  exact ⟨fun H x hx he => (hder x he) ▸ H x hx ((hlevel x).2 he),
    fun H x hx he => (hder x ((hlevel x).1 he)).symm ▸ H x hx ((hlevel x).1 he)⟩

end Strands

open Function Manifold MovingPolarExterior
open scoped Manifold TauCeti.ManifoldWeakWhitney

section FramedExteriors

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Metric.sphere (0 : E) 1
local notation "JS" => 𝓡 2
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ) JS
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

variable {K : Type*} {M : Type} [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
  {I : ModelWithCorners ℝ ℝ K} [IsManifold I ∞ M]

local notation "W" => FramedCurveMaps I JP M (ℝ × A)

private def polarShellDiffeomorph (hcb : c < b) (s : ℝ) :
    (ℝ × A) ≃ₘ⟮JP, JP⟯ (ℝ × A) :=
  Diffeomorph.prodCongr
    (productRadius (a := a) (d := a - s ^ 2) (sub_le_self a (sq_nonneg s)) hcb)
    (Diffeomorph.refl JS A ∞)

private theorem contMDiff_polarShellDiffeomorph (hcb : c < b) :
    ContMDiff (𝓘(ℝ).prod JP) JP ∞
      (fun z : ℝ × (ℝ × A) => polarShellDiffeomorph (a := a) hcb z.1 z.2) := by
  have hs : ContDiff ℝ ∞ (transportedHeight a c b (fun s : ℝ => a - s ^ 2) Prod.snd) :=
    contDiff_transportedHeight (contDiff_const.sub (contDiff_id.pow 2)) contDiff_snd
  exact ((hs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd.fst)).prodMk
    contMDiff_snd.snd).congr fun z => Prod.ext (productRadius_apply _ hcb _) rfl

private theorem contMDiff_polarShellDiffeomorph_symm (hcb : c < b) :
    ContMDiff (𝓘(ℝ).prod JP) JP ∞
      (fun z : ℝ × (ℝ × A) => (polarShellDiffeomorph (a := a) hcb z.1).symm z.2) := by
  have hs : ContDiff ℝ ∞ (transportedHeight a c b (fun s : ℝ => a - s ^ 2) Prod.snd) :=
    contDiff_transportedHeight (contDiff_const.sub (contDiff_id.pow 2)) contDiff_snd
  let f (s : ℝ) := productRadius (a := a) (d := a - s ^ 2) (sub_le_self a (sq_nonneg s)) hcb
  have hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun z : ℝ × ℝ => f z.1 z.2) :=
    (hs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).congr
      fun z => (productRadius_apply _ hcb _)
  exact ((Diffeomorph.contMDiff_symm_family hf (by simp)).comp
    (contMDiff_fst.prodMk contMDiff_snd.fst)).prodMk contMDiff_snd.snd

private theorem continuous_pushShell (hcb : c < b) :
    Continuous (fun z : ℝ × W => pushFramedCurve (polarShellDiffeomorph (a := a) hcb z.1) z.2) :=
  continuous_mapCurve (I := I) (M := M) (IP := 𝓘(ℝ)) (N := ℝ × A) (N' := ℝ × A)
    (J := JP) (J' := JP) (fun s => (polarShellDiffeomorph (a := a) hcb s).toContMDiffMap)
    (contMDiff_polarShellDiffeomorph (a := a) hcb)

private theorem continuous_pullShell (hcb : c < b) :
    Continuous (fun z : ℝ × W =>
      pushFramedCurve (polarShellDiffeomorph (a := a) hcb z.1).symm z.2) :=
  continuous_mapCurve (I := I) (M := M) (IP := 𝓘(ℝ)) (N := ℝ × A) (N' := ℝ × A)
    (J := JP) (J' := JP) (fun s => (polarShellDiffeomorph (a := a) hcb s).symm.toContMDiffMap)
    (contMDiff_polarShellDiffeomorph_symm (a := a) hcb)


/-- The ambient product collar diffeomorphism carrying the wall from `a` to `d`
and preserving the direction sphere (F 388–398). -/
def wallDiffeomorph (hcb : c < b) {d : ℝ} (hd : d ≤ a) :
    (ℝ × A) ≃ₘ⟮JP, JP⟯ (ℝ × A) :=
  Diffeomorph.prodCongr (productRadius hd hcb) (Diffeomorph.refl JS A ∞)

private theorem wallDiffeomorph_congr (hcb : c < b) {d e : ℝ} (hd : d ≤ a)
    (he : e ≤ a) (h : d = e) : wallDiffeomorph hcb hd = wallDiffeomorph hcb he := by
  subst e
  rfl

private theorem wallDiffeomorph_eq (hcb : c < b) {d : ℝ} (hd : d ≤ a) :
    polarShellDiffeomorph (a := a) hcb (Real.sqrt (a - d)) = wallDiffeomorph hcb hd :=
  wallDiffeomorph_congr hcb _ hd (by rw [Real.sq_sqrt (sub_nonneg.mpr hd), sub_sub_cancel])

variable (d : C(P, Icc 0 a))

/-- Product shell transport on parametrized curves and their two tangent
representatives in the weak Whitney topology (F 388–398). -/
def wallCurveHomeomorph (hcb : c < b) : P × W ≃ₜ P × W where
  toFun z := (z.1, pushFramedCurve (wallDiffeomorph hcb (d z.1).property.2) z.2)
  invFun z := (z.1, pushFramedCurve (wallDiffeomorph hcb (d z.1).property.2).symm z.2)
  left_inv z := Prod.ext rfl (pushFramedCurve_inverse _ _)
  right_inv z := Prod.ext rfl
    (pushFramedCurve_inverse (wallDiffeomorph hcb (d z.1).property.2).symm _)
  continuous_toFun := by
    let q : P → ℝ := fun p => Real.sqrt (a - d p)
    have hq : Continuous q := Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_subtypeVal.comp d.continuous))
    refine continuous_fst.prodMk (((continuous_pushShell (I := I) (M := M) (a := a) hcb).comp
      ((hq.comp continuous_fst).prodMk continuous_snd)).congr fun z => ?_)
    exact congrArg (fun φ => pushFramedCurve φ z.2) (wallDiffeomorph_eq hcb (d z.1).property.2)
  continuous_invFun := by
    let q : P → ℝ := fun p => Real.sqrt (a - d p)
    have hq : Continuous q := Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_subtypeVal.comp d.continuous))
    refine continuous_fst.prodMk (((continuous_pullShell (I := I) (M := M) (a := a) hcb).comp
      ((hq.comp continuous_fst).prodMk continuous_snd)).congr fun z => ?_)
    exact congrArg (fun φ => pushFramedCurve φ.symm z.2) (wallDiffeomorph_eq hcb (d z.1).property.2)

/-- The actual core of a weak Whitney family has the same transverse levels
above the support before and after changing the wall. This also applies when
the wall reaches the exceptional sphere (F 382–398, 399–401). -/
theorem wallCurveHomeomorph_isTransverseLevel (hcb : c < b) (z : P × W)
    {l : ℝ} (hl : b ≤ l) :
    IsTransverseLevel I (Prod.fst ∘ ((wallCurveHomeomorph d hcb) z).2.1) l ↔
      IsTransverseLevel I (Prod.fst ∘ z.2.1) l := by
  let radius := productRadius (d z.1).property.2 hcb
  have hLevel : radius l = l :=
    (productRadius_apply (d z.1).property.2 hcb l).trans (productMoveRadius_outer hcb hl)
  change IsTransverseLevel I (radius ∘ Prod.fst ∘ z.2.1) l ↔
    IsTransverseLevel I (Prod.fst ∘ z.2.1) l
  simpa only [hLevel] using
    (isTransverseLevel_comp_heightDiffeomorph (I := I) radius (Prod.fst ∘ z.2.1) l)

variable {ι : Type*} (u : ι → A) (v : ∀ i : ι, Fin 2 → TangentSpace JS (u i))
  (source : SourceCollars I M ι)

local notation "Fibre" => fun r : ℝ =>
  FramedExterior source (polarMarkings u v r) (Prod.fst ⁻¹' Ici r) (Prod.fst ⁻¹' Set.singleton r)

/-- The variable-wall exteriors with their core and normal representatives
measured in the weak Whitney topology of the polar cylinder (F 388–398). -/
abbrev MovingFramedExterior := {z : P × W // ∃ f : Fibre (d z.1), f.val = z.2}

/-- The fixed positive exterior and all its moving wall extensions are
homeomorphic over the parameter in the weak Whitney topology, including the
fibres at radius zero (F 388–398). -/
def movingFramedExteriorHomeomorph (hac : a < c) (hcb : c < b) :
    P × Fibre a ≃ₜ MovingFramedExterior d u v source := by
  let e (p : P) : Fibre a ≃ₜ Fibre (d p) :=
    parametrizedPolarComparison u v (d p).property.2 hac hcb source
  let f := wallCurveHomeomorph (I := I) (M := M) d hcb
  let put (x : P × Fibre a) : MovingFramedExterior d u v source :=
    ⟨f (x.1, x.2.val), e x.1 x.2, rfl⟩
  let take (y : MovingFramedExterior d u v source) : Fibre a := (e y.val.1).symm y.property.choose
  have htake (y : MovingFramedExterior d u v source) : (take y).val = (f.symm y.val).2 :=
    congrArg (pushFramedCurve (wallDiffeomorph hcb (d y.val.1).property.2).symm)
      y.property.choose_spec
  refine
    { toFun := put
      invFun := fun y => (y.val.1, take y)
      left_inv := fun x => Prod.ext rfl ((e x.1).symm_apply_eq.mpr
        (Subtype.ext (put x).property.choose_spec))
      right_inv := fun y => Subtype.ext (Prod.ext rfl ((congrArg Subtype.val
        ((e y.val.1).apply_symm_apply y.property.choose)).trans y.property.choose_spec))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact (f.continuous.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  · exact (continuous_fst.comp continuous_subtypeVal).prodMk (continuous_induced_rng.mpr
      (((continuous_snd.comp f.symm.continuous).comp continuous_subtypeVal).congr
        fun y => (htake y).symm))

end FramedExteriors
end ExoticS4.Annular.BlownUpShell

namespace ExoticS4.ExteriorCutLevels

open CategoryTheory Opposite Set Annular.BlownUpShell Annular.MeridionalCut
open scoped ContDiff Simplicial

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {ι : Type} [Finite ι] {a c b : ℝ} {d : Q → ℝ} {h : ι → Q × ℝ → ℝ}

/-- The same compact parametrizations of strands give the same regular-level
open after the shell has been extended down to its new wall (F 382–398).
The comparison holds for every strand on a substitution arrow. -/
theorem transverseLevelOpen_transportedHeight (hcb : c < b) (hd : ContDiff ℝ ∞ d)
    (hdle : ∀ p, d p ≤ a) (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i))
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) {l : ℝ} (hl : b < l) :
    transverseLevelOpen K (fun i => transportedHeight a c b d (h i)) hK
      (fun i => contDiff_transportedHeight hd (hh i)) l = transverseLevelOpen K h hK hh l := by
  ext p
  change ((p, l) ∈ goodLevels univ K (fun i => transportedHeight a c b d (h i))
    (fun e : Empty => e.elim)) ↔ (p, l) ∈ goodLevels univ K h (fun e : Empty => e.elim)
  simp only [goodLevels, mem_ofPred_eq, mem_univ, true_and]
  exact and_congr (forall_congr' fun i => regularCutOn_transportedHeight_iff (hcb := hcb)
    hd hdle (hh i) (K i) p hl) Iff.rfl

/-- At a retained level the center-clearance test can use either of two
identical transverse opens on each arrow (F 399–426, 830–854). -/
theorem exteriorLevelOpen_congr {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    {E : SSet.{0}} {P : TopCat.{0}} (charts : E _⦋0⦌ → List (CutTangle.InputChart o cut))
    (height : C(P × cut.Face, ℝ)) (U V : E _⦋1⦌ → ℝ → TopologicalSpace.Opens P)
    (l : ℝ) (hUV : ∀ e, U e l = V e l) :
    exteriorLevelOpen charts height U l = exteriorLevelOpen charts height V l := by
  apply TopologicalSpace.Opens.ext
  exact congrArg (fun f : E _⦋1⦌ → TopologicalSpace.Opens P =>
    ⋃ e : TopCat.discrete.obj (E _⦋1⦌),
      ((f e : Set P) ∩ ⋂ x ∈ arrowCharts charts e, {p | height (p, inputCenter x) ≠ l}) ×ˢ {e})
    (funext hUV)

end ExoticS4.ExteriorCutLevels

namespace ExoticS4.FaceExteriorSubstitution

open CategoryTheory Set ExteriorCutLevels
open Annular.BlownUpShell
open scoped ContDiff Simplicial

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj)

/-- On each arrow of an exterior substitution, compact strand parametrizations
above the support of the deformation give the identical marked level conditions.
This includes the two adjacent arrows, their composite and the units of a
string with one intermediate object (F 385–426, 830–854). -/
theorem openedLevelOpen_shellTransport (t : CutTangle cut T)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : S.diagram.exteriors _⦋1⦌ → Type} [∀ e, Finite (ι e)]
    {a c b : ℝ} (hcb : c < b) (d : Q → ℝ) (hd : ContDiff ℝ ∞ d) (hdle : ∀ p, d p ≤ a)
    (K : ∀ e, ι e → Set ℝ) (h : ∀ e, ι e → Q × ℝ → ℝ)
    (hK : ∀ e i, IsCompact (K e i)) (hh : ∀ e i, ContDiff ℝ ∞ (h e i))
    (height : C(Q × cut.Face, ℝ)) {l : ℝ} (hl : b < l) :
    S.openedLevelOpen (P := TopCat.of Q) t (exteriorLevelOpen (P := TopCat.of Q) S.charts height
      (fun e => transverseLevelOpen (K e) (fun i => transportedHeight a c b d (h e i)) (hK e)
        (fun i => contDiff_transportedHeight hd (hh e i)))) l =
    S.openedLevelOpen (P := TopCat.of Q) t (exteriorLevelOpen (P := TopCat.of Q) S.charts height
      (fun e => transverseLevelOpen (K e) (h e) (hK e) (hh e))) l := by
  let U (e : S.diagram.exteriors _⦋1⦌) := transverseLevelOpen (K e) (h e) (hK e) (hh e)
  let U' (e : S.diagram.exteriors _⦋1⦌) := transverseLevelOpen (K e)
    (fun i => transportedHeight a c b d (h e i)) (hK e)
    (fun i => contDiff_transportedHeight hd (hh e i))
  have hU (e : S.diagram.exteriors _⦋1⦌) : U' e l = U e l :=
    transverseLevelOpen_transportedHeight hcb hd hdle (K e) (hK e) (hh e) hl
  exact congrArg (TopologicalSpace.Opens.comap
    ((S.openedExteriorFlags (P := TopCat.of Q) t).app (Opposite.op ⦋1⦌)).hom)
    (exteriorLevelOpen_congr (P := TopCat.of Q) S.charts height U' U l hU)

end ExoticS4.FaceExteriorSubstitution

namespace ExoticS4.Annular.MovingPolarExterior

open BlownUpShell CategoryTheory Manifold Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : E) 1
local notation "Polar" => ℝ × S
local notation "JY" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "JX" => ModelWithCorners.prod 𝓘(ℝ, E) (𝓡 2)
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

variable {P : Type} [TopologicalSpace P] {K : Type*} [TopologicalSpace K]
  {M : Type} [TopologicalSpace M] [ChartedSpace K M]
  {I : ModelWithCorners ℝ ℝ K} [IsManifold I ∞ M]
  (center : P → E) (frame : P → E ≃L[ℝ] E) {ι : Type*}
  (u : ι → S) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
  (source : SourceCollars I M ι) {a c b : ℝ} (d : C(P, Icc 0 a))

/-- The moving exterior in physical incidence coordinates, with the parameter
and direction labels kept when the input wall reaches radius zero (F 388–398). -/
abbrev VariableWallExterior :=
  {z : P × FramedCurveMaps I JX M (E × S) //
    ∃ f : FramedExterior source (polarMarkings u v (d z.1))
      {x : Polar | (d z.1 : ℝ) ≤ x.1} {x : Polar | x.1 = (d z.1 : ℝ)},
      mapCurve (writeMap (center z.1, frame z.1)) f.val = z.2}

/-- The fibrewise inverse-radius map identifies the variable-wall incidence
space with the weak Whitney space in its moving polar coordinates (F 388–398). -/
def variableWallExteriorPolar (h : ContinuousFrame center frame) :
    VariableWallExterior center frame u v source d ≃ₜ MovingFramedExterior d u v source := by
  let take (z : VariableWallExterior center frame u v source d) :
      MovingFramedExterior d u v source :=
    ⟨(z.val.1, z.property.choose.val), z.property.choose, rfl⟩
  have choose_eq (z : VariableWallExterior center frame u v source d) :
      z.property.choose.val = mapCurve (readMap (center z.val.1, (frame z.val.1).symm)) z.val.2 :=
    (read_write z.val.1 z.property.choose.val).symm.trans
      (congrArg (mapCurve (readMap (center z.val.1, (frame z.val.1).symm))) z.property.choose_spec)
  let put (z : MovingFramedExterior d u v source) :
      VariableWallExterior center frame u v source d :=
    ⟨(z.val.1, mapCurve (writeMap (center z.val.1, frame z.val.1)) z.val.2), z.property.choose,
      congrArg (mapCurve (writeMap (center z.val.1, frame z.val.1))) z.property.choose_spec⟩
  exact
    { toFun := take
      invFun := put
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.property.choose_spec)
      right_inv := fun z => Subtype.ext (Prod.ext rfl ((choose_eq (put z)).trans (read_write _ _)))
      continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
        (((continuous_read h).comp continuous_subtypeVal).congr fun z =>
          (choose_eq z).symm)).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_write h).comp continuous_subtypeVal)).subtype_mk _ }

/-- The actual moving framed exteriors in one affine incidence chart compare
over the moving centre, frame and wall, down to the exceptional sphere. This
homeomorphism uses the weak Whitney topology of the physical core and the
two tangent representatives (F 388–398). -/
def variableWallComparison (h : ContinuousFrame center frame) (hac : a < c) (hcb : c < b) :
    Exterior center frame source (polarMarkings u v a)
      {x : Polar | a ≤ x.1} {x : Polar | x.1 = a} ≃ₜ
      VariableWallExterior center frame u v source d :=
  (exteriorProduct source (polarMarkings u v a) _ _ h).trans
    ((movingFramedExteriorHomeomorph d u v source hac hcb).trans
      (variableWallExteriorPolar center frame u v source d h).symm)

/-- Relative singular chains of the moving framed exterior spaces compare
against any prescribed parameter faces (F 385–398). -/
def variableWallRelativeChains (k : Type) [CommRing k]
    (h : ContinuousFrame center frame) (hac : a < c) (hcb : c < b) (B : Set P) :=
  let e := variableWallComparison center frame u v source d h hac hcb
  let X := TopCat.of (Exterior center frame source (polarMarkings u v a)
    {x : Polar | a ≤ x.1} {x : Polar | x.1 = a})
  let Z := TopCat.of (VariableWallExterior center frame u v source d)
  let before : Set X := {x | x.val.1 ∈ B}
  let after : Set Z := {y | y.val.1 ∈ B}
  ((TopPair.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).mapIso
    (TopPair.ofSubsetIso (X := X) (Y := Z) (B := before) (B' := after) e (fun _ => Iff.rfl))

end ExoticS4.Annular.MovingPolarExterior
