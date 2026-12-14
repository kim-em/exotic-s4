import ExoticS4.Paper.Manifold.SatelliteAngularCutoffJacobian
import ExoticS4.Paper.Manifold.SatelliteUniformRoundedRimCoordinates

/-!
# Angularly supported compression of the rounded outer rim continuations

On a compact set of lifted native angles strictly on the chosen side of the
separating chord, the end transition and the identity wall transition admit
signed-depth compression with an angular cutoff in common wall coordinates.
Their angular and normal partial derivatives and oriented Jacobian determinants
stay positive (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

open private kc kmono ksmall from ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

private abbrev Pt := ℝ × ℝ
private abbrev Ax : Pt := (1,0)
private abbrev Ay : Pt := (0,1)
private abbrev Flat := 𝓘(ℝ,ℝ × ℝ)

private theorem depth_regular (a : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (angularCutoffDepth a η) :=
  contDiff_snd.add ((hη.comp contDiff_fst).mul (((kc a).comp contDiff_snd).sub contDiff_snd))

private theorem depth_bound (a : ℝ) {η : ℝ → ℝ} (p : Pt) (h₀ : 0 ≤ η p.1) (h₁ : η p.1 ≤ 1) :
    |angularCutoffDepth a η p| ≤ |p.2| := by
  let s := Real.smoothTransition ((p.2/a)^2-1)
  have he : angularCutoffDepth a η p = p.2 * (1-η p.1*(1-s)) := by
    unfold angularCutoffDepth compressedDepth; dsimp [s]; ring
  have hs₀ : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs₁ : s ≤ 1 := Real.smoothTransition.le_one _
  have h := mul_le_mul h₁ (show 1-s ≤ 1 by linarith) (by linarith) zero_le_one
  rw [he,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-η p.1*(1-s))]
  exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hs₁)])

private theorem diff_bound (a d : ℝ) : |compressedDepth a d-d| ≤ |d| := by
  rw [compressedDepth,← mul_sub_one,abs_mul]
  have h := Real.smoothTransition.le_one ((d/a)^2-1)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (by linarith [Real.smoothTransition.nonneg ((d/a)^2-1)])

/-- Given differentiability of the depth function and the original lift at the
stated points, the compressed lift has the displayed normal partial derivative
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem angularCompressLift_normal {c : ℝ} {k : Pt → ℝ} {T : Pt → Pt} {p : Pt}
    (hk : DifferentiableAt ℝ k p) (hT : DifferentiableAt ℝ T (p.1, k p)) :
    ((fderiv ℝ (angularCompressLift c k T) p) Ay).2 =
      c + ((fderiv ℝ k p) Ay) * (((fderiv ℝ T (p.1,k p)) Ay).2-c) := by
  let B := fderiv ℝ k p
  let A := fderiv ℝ T (p.1,k p)
  let C := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod B
  let E := (0 : Pt →L[ℝ] ℝ).prod (c • (ContinuousLinearMap.snd ℝ ℝ ℝ - B))
  have hC : HasFDerivAt (fun q : Pt ↦ (q.1,k q)) C p := hasFDerivAt_fst.prodMk hk.hasFDerivAt
  have hE : HasFDerivAt (fun q : Pt ↦ (0,c*(q.2-k q))) E p :=
    (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) p).prodMk ((hasFDerivAt_snd.sub hk.hasFDerivAt).const_mul c)
  have h := (hT.hasFDerivAt.comp p hC).add hE
  change HasFDerivAt (angularCompressLift c k T) (A.comp C + E) p at h
  have hCY : C Ay = (B Ay) • Ay := by ext <;> simp [C,Ay]
  rw [h.fderiv,add_apply,ContinuousLinearMap.comp_apply,hCY,map_smul]
  change B Ay * (A Ay).2 + c*(1-B Ay) = c + B Ay*((A Ay).2-c)
  ring

private theorem normal_eq {T : Pt → Pt} {p : Pt} (h : DifferentiableAt ℝ T p) :
    ((fderiv ℝ T p) Ay).2 = deriv (fun d ↦ (T (p.1,d)).2) p.2 := by
  rcases p with ⟨x,t⟩
  have H := h.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun r : ℝ ↦ (x,r)) (0,1) t from
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h' : HasDerivAt (fun d ↦ (T (x,d)).2) ((fderiv ℝ T (x,t)) Ay).2 t := H.snd
  exact h'.deriv.symm

private theorem old_positive_near {T : Pt → Pt} {η : ℝ → ℝ} {c x : ℝ}
    (hη : ContDiff ℝ ∞ η) (hT : IsLocalDiffeomorphAt Flat Flat ∞ T (x, 0))
    (hfix : ∀ᶠ θ in 𝓝 x, T (θ, 0) = (θ, 0))
    (hc : c < deriv (fun d ↦ (T (x, d)).2) 0) :
    ∀ᶠ v : ℝ × (ℝ × ℝ) in 𝓝 (x,(0,0)),
      let A := fderiv ℝ T (v.1,v.2.2)
      c < (A Ay).2 ∧ c*(A Ax).1 < jacobian A ∧
        |deriv η v.1| * |v.2.1| * |(A Ay).1| < (A Ax).1 := by
  have hd := hT.contMDiffAt.contDiffAt
  have hf := hd.differentiableAt (by simp)
  have haxis : (fderiv ℝ T (x,0)) Ax = Ax := by
    have H := hf.hasFDerivAt.comp_hasDerivAt x (show HasDerivAt (fun r : ℝ ↦ (r,(0:ℝ))) Ax x from
      (hasDerivAt_id x).prodMk (hasDerivAt_const _ _))
    exact (H.congr_of_eventuallyEq (hfix.mono fun _ h ↦ h.symm)).unique
      ((hasDerivAt_id x).prodMk (hasDerivAt_const _ _))
  let v₀ : ℝ × (ℝ × ℝ) := (x,(0,0))
  let A (v : ℝ × (ℝ × ℝ)) := fderiv ℝ T (v.1,v.2.2)
  have ha : ContinuousAt A v₀ := (hd.continuousAt_fderiv (by simp)).comp
    (x := v₀) (f := fun v : ℝ × (ℝ × ℝ) ↦ (v.1,v.2.2))
    (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd))
  have hx := ha.clm_apply (continuousAt_const (y := Ax))
  have hy := ha.clm_apply (continuousAt_const (y := Ay))
  have hj : ContinuousAt (fun v ↦ jacobian (A v)) v₀ := (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)
  have hδ : ContinuousAt (fun v : ℝ × (ℝ × ℝ) ↦ |deriv η v.1| * |v.2.1| * |((A v) Ay).1|) v₀ :=
    (((hη.continuous_deriv (by simp)).continuousAt.comp continuousAt_fst).abs.mul
      (continuous_fst.comp continuous_snd).continuousAt.abs).mul hy.fst.abs
  have hc' : c < (A v₀ Ay).2 := (normal_eq hf).symm ▸ hc
  have hx' : A v₀ Ax = Ax := haxis
  have hj' : c*(A v₀ Ax).1 < jacobian (A v₀) := by
    unfold jacobian
    rw [hx']; simpa [Ax] using hc'
  have hs' : |deriv η v₀.1| * |v₀.2.1| * |(A v₀ Ay).1| < (A v₀ Ax).1 := by rw [hx']; simp [v₀]
  exact ((continuousAt_const.eventually_lt hy.snd hc').and
    ((continuousAt_const.mul hx.fst).eventually_lt hj hj')).and
      (hδ.eventually_lt hx.fst hs') |>.mono fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩

/-- Given a compression radius, a slope, an angular cutoff and a lift, record
smoothness, positive angular and normal partial derivatives, positive oriented
Jacobian determinant, the prescribed values, and preservation of the sign of
depth (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
structure AngularCompressionOn (a c : ℝ) (η : ℝ → ℝ) (T : Pt → Pt) (v : Pt) : Prop where
  smooth : ContDiffAt ℝ ∞ (angularCompressLift c (angularCutoffDepth a η) T) v
  angular_pos : 0 < ((fderiv ℝ (angularCompressLift c (angularCutoffDepth a η) T) v) Ax).1
  normal_pos : 0 < ((fderiv ℝ (angularCompressLift c (angularCutoffDepth a η) T) v) Ay).2
  jacobian_pos : 0 < jacobian (fderiv ℝ (angularCompressLift c (angularCutoffDepth a η) T) v)
  fixed : v.2 = 0 → angularCompressLift c (angularCutoffDepth a η) T v = v
  agrees : η v.1 = 0 ∨ 2*a ≤ |v.2| → angularCompressLift c (angularCutoffDepth a η) T v = T v
  affine : η v.1 = 1 → |v.2| ≤ a → angularCompressLift c (angularCutoffDepth a η) T v = (v.1,c*v.2)
  depth_neg : (angularCompressLift c (angularCutoffDepth a η) T v).2 < 0 ↔ v.2 < 0
  depth_pos : 0 < (angularCompressLift c (angularCutoffDepth a η) T v).2 ↔ 0 < v.2

private theorem compression_on_compact {C S : Set ℝ} (hC : IsCompact C) (hS : IsOpen S)
    (hCS : C ⊆ S) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {T : Pt → Pt}
    (hT : ∀ v ∈ S ×ˢ Ioo (-r) r, IsLocalDiffeomorphAt Flat Flat ∞ T v)
    (hfix : ∀ x ∈ S, T (x, 0) = (x, 0))
    (hgap : ∀ x ∈ C, c < deriv (fun d ↦ (T (x, d)).2) 0)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1) :
    ∃ (U : Set ℝ) (δ : ℝ), IsOpen U ∧ C ⊆ U ∧ U ⊆ S ∧ 0 < δ ∧ δ < r ∧
      ∀ a : ℝ, 0 < a → ∀ v ∈ U ×ˢ Ioo (-δ) δ, AngularCompressionOn a c η T v := by
  let good := {v : ℝ × (ℝ × ℝ) | let A := fderiv ℝ T (v.1,v.2.2)
    c < (A Ay).2 ∧ c*(A Ax).1 < jacobian A ∧ |deriv η v.1| * |v.2.1| * |(A Ay).1| < (A Ax).1}
  have line : C ×ˢ ({(0,0)} : Set (ℝ × ℝ)) ⊆ interior good := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = (0,0) := ht
    apply mem_interior_iff_mem_nhds.mpr
    exact old_positive_near hη (hT (x,0) ⟨hCS hx,by constructor <;> linarith⟩)
      (Filter.mem_of_superset (hS.mem_nhds (hCS hx)) (fun y hy ↦ hfix y hy)) (hgap x hx)
  obtain ⟨U,V,hU,hV,hCU,h₀V,hUV⟩ :=
    generalized_tube_lemma hC isCompact_singleton isOpen_interior line
  obtain ⟨l,hl,hball⟩ := Metric.isOpen_iff.mp hV (0,0) (h₀V rfl)
  let δ := min (l/2) (r/2)
  have hδ : 0 < δ := lt_min (half_pos hl) (half_pos hr)
  have hδl : δ < l := (min_le_left ..).trans_lt (half_lt_self hl)
  have hδr : δ < r := (min_le_right ..).trans_lt (half_lt_self hr)
  refine ⟨U ∩ S,δ,hU.inter hS,subset_inter hCU hCS,inter_subset_right,hδ,hδr,?_⟩
  intro a ha
  let k := angularCutoffDepth a η
  let M := angularCompressLift c k T
  have hpoint (x t : ℝ) (hx : x ∈ U ∩ S) (ht : t ∈ Ioo (-δ) δ) :
      ContDiffAt ℝ ∞ M (x,t) ∧ 0 < ((fderiv ℝ M (x,t)) Ax).1 ∧
      0 < ((fderiv ℝ M (x,t)) Ay).2 ∧ 0 < jacobian (fderiv ℝ M (x,t)) := by
    let v := (x,t)
    let u := k v
    have hab : |t| < δ := abs_lt.mpr ht
    have hub : |u| ≤ |t| := depth_bound a v (hηv x).1 (hηv x).2
    have hum : (t,u) ∈ V := hball (by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      simpa only [Real.dist_eq,sub_zero] using ⟨hab.trans hδl,hub.trans_lt (hab.trans hδl)⟩)
    have hg : (x,(t,u)) ∈ good := interior_subset (hUV ⟨hx.1,hum⟩)
    have hTu := (hT (x,u) ⟨hx.2,abs_lt.mp (hub.trans_lt (hab.trans hδr))⟩).contMDiffAt.contDiffAt
    have hk := (depth_regular a hη).contDiffAt (x := v)
    have hsm : ContDiffAt ℝ ∞ M v := (hTu.comp v (contDiffAt_fst.prodMk hk)).add
      (contDiffAt_const.prodMk (contDiffAt_const.mul (contDiffAt_snd.sub hk)))
    have hηd := hη.differentiable (by simp) x
    have hmix : |deriv η x| * |compressedDepth a t-t| * |((fderiv ℝ T (x,u)) Ay).1| <
        ((fderiv ℝ T (x,u)) Ax).1 := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (diff_bound a t) (abs_nonneg _)) (abs_nonneg _)) hg.2.2
    have hD := angularCompressLift_cutoff_derivatives_pos (a := a) (p := v)
      hc hηd (hηv x).1 (hηv x).2 (hTu.differentiableAt (by simp)) hg.2.1.le hmix
    have hN := angularCompressLift_normal (c := c) (hk.differentiableAt (by simp))
      (hTu.differentiableAt (by simp))
    have hBy : 0 ≤ (fderiv ℝ k v) Ay := by
      rw [(angularCutoffDepth_partials a (p := v) hηd).2]
      exact add_nonneg (sub_nonneg.mpr (hηv x).2) (mul_nonneg (hηv x).1 (kmono a).deriv_nonneg)
    refine ⟨hsm,hD.1,?_,hD.2⟩
    change 0 < ((fderiv ℝ (angularCompressLift c (angularCutoffDepth a η) T) v) Ay).2
    rw [hN]
    exact add_pos_of_pos_of_nonneg hc (mul_nonneg hBy (sub_nonneg.mpr hg.1.le))
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  have h := hpoint x t hx ht
  have hz : M (x,0) = (x,0) := by
    simp [M,angularCompressLift,k,angularCutoffDepth,compressedDepth,hfix x hx.2]
  let g (t : ℝ) := (M (x,t)).2
  have hmono : StrictMonoOn g (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · intro t hmem
      exact (continuousAt_snd.comp ((hpoint x t hx hmem).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
    · intro t hmem
      have hh := hpoint x t hx (interior_subset hmem)
      exact (normal_eq (hh.1.differentiableAt (by simp))) ▸ hh.2.2.1
  have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hg₀ : g 0 = 0 := congrArg Prod.snd hz
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_,?_,?_,?_,?_⟩
  · intro he; obtain rfl : t = 0 := he; exact hz
  · rintro (he|he)
    · exact angularCompressLift_cutoff_zero a c η T _ he
    · exact angularCompressLift_cutoff_outer a c η T _ ha he
  · intro he hab
    rw [angularCompressLift_cutoff_one a c η T _ he]
    change T (x,compressedDepth a t) + (0,c*(t-compressedDepth a t)) = _
    rw [ksmall ha hab,hfix x hx.2]; simp
  · simpa only [hg₀] using hmono.lt_iff_lt ht h₀
  · simpa only [hg₀] using hmono.lt_iff_lt h₀ ht


end ExoticS4.KnotBar.SignedDepth

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas


/-- Given a supplied planar diffeomorphism `E` fixing `0` and `1`, a compact set of lifted native
angles strictly on the chosen side of the separating chord, and a smooth angular cutoff with values
in `[0, 1]`, the rounded end and wall continuations admit compression in common wall coordinates at
any rounding parameter. The compressed maps fix the zero-depth line and have positive angular and
signed normal partial derivatives and positive Jacobian determinants on one open product
neighborhood of the compact set at depth zero. On their respective signed-depth sides, they give
the original seam replacement where the cutoff vanishes or the absolute depth is at least twice the
compression radius (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_roundedRim_angular_compression (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1) (C : Set ℝ) (hC : IsCompact C)
    (hreg : ∀ θ ∈ C, if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1) {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (F : ℝ × ℝ → ℝ × ℝ) (A : Set ℝ) (r c : ℝ),
      IsOpen A ∧ C ⊆ A ∧ 0 < r ∧ r < R ∧ 0 < c ∧
      (∀ θ d, B (θ+2*Real.pi,d) = B (θ,d) ∧ F (θ+2*Real.pi,d) = F (θ,d)+(2*Real.pi,0)) ∧
      ∀ a : ℝ, 0 < a → ∀ v ∈ A ×ˢ Ioo (-r) r,
        let L := angularCompressLift c (angularCutoffDepth a η) F
        let W := angularCompressLift c (angularCutoffDepth a η) id
        IsLocalDiffeomorphAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) ∞ B v ∧
        AngularCompressionOn a c η F v ∧ AngularCompressionOn a c η id v ∧
        ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1,v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v) ∧
          (η v.1 = 0 ∨ 2*a ≤ |v.2| →
            (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (L v)) ∧
            (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B (W v))) := by
  obtain ⟨B,F,S,r,m,hS,hCS,hr,hrR,hm,hdeck,hdata⟩ :=
    exists_uniform_roundedRim_coordinates p hp e b n s E h₀ h₁ C hC hreg hR
  let c := min m 1 / 2
  have hc : 0 < c := half_pos (lt_min hm zero_lt_one)
  have hc' : c < min m 1 := half_lt_self (lt_min hm zero_lt_one)
  have hzero (x : ℝ) (hx : x ∈ S) : (x,(0:ℝ)) ∈ S ×ˢ Ioo (-r) r := ⟨hx,neg_lt_zero.mpr hr,hr⟩
  have hF (v : ℝ × ℝ) (hv : v ∈ S ×ˢ Ioo (-r) r) :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F v ∧
      m < deriv (fun d ↦ (F (v.1, d)).2) v.2 ∧ (v.2 = 0 → F v = v) := by
    obtain ⟨_, hlocal, hnormal, hfixed, _⟩ := hdata v hv
    exact ⟨hlocal, hnormal, hfixed⟩
  obtain ⟨U,δ,hU,hCU,hUS,hδ,hδr,hL⟩ := compression_on_compact hC hS hCS hr hc
    (T := F) (fun v hv ↦ (hF v hv).1) (fun x hx ↦ (hF _ (hzero x hx)).2.2 rfl)
    (fun x hx ↦ (hc'.trans_le (min_le_left ..)).trans (hF _ (hzero x (hCS hx))).2.1) hη hηv
  obtain ⟨V,l,hV,hCV,hVS,hl,hlr,hW⟩ := compression_on_compact hC hS hCS hr hc
    (T := id) (fun v _ ↦ (Diffeomorph.refl 𝓘(ℝ,ℝ × ℝ) (ℝ × ℝ) ∞).isLocalDiffeomorph v)
    (fun _ _ ↦ rfl) (fun x _ ↦ by
      change c < deriv (fun d : ℝ ↦ d) 0
      rw [deriv_id'']; exact hc'.trans_le (min_le_right ..)) hη hηv
  refine ⟨B,F,U ∩ V,min δ l,c,hU.inter hV,subset_inter hCU hCV,lt_min hδ hl,
    (min_le_left ..).trans_lt (hδr.trans hrR),hc,hdeck,?_⟩
  intro a ha v hv L W
  have hab := abs_lt.mpr hv.2
  have hu := hL a ha v ⟨hv.1.1,abs_lt.mp (hab.trans_le (min_le_left ..))⟩
  have hw := hW a ha v ⟨hv.1.2,abs_lt.mp (hab.trans_le (min_le_right ..))⟩
  obtain ⟨hb,_,_,_,q,hq,hmem,he,hwall⟩ := hdata v ⟨hUS hv.1.1,
    abs_lt.mp ((hab.trans_le (min_le_left ..)).trans hδr)⟩
  exact ⟨hb,hu,hw,q,hq,hmem,he,hwall,fun h ↦
    ⟨fun hd ↦ (he hd).trans (congrArg B (hu.agrees h).symm),
      fun hd ↦ (hwall hd).trans (congrArg B (hw.agrees h).symm)⟩⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
