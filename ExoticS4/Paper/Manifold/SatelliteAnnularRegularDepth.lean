import ExoticS4.Paper.Manifold.SatelliteAnnularCollarInterpolation
import ExoticS4.Paper.Manifold.SatelliteAnnularCollarGluing
import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnulusBoundary

/-!
# Regular depth from inward derivatives on the annulus boundary

For the annuli of X, §2.2, lines 652–656, and §2.4, lines 864–883, a smooth regular
interior depth with positive inward derivatives at the bounding circles can be
made affine in the normal coordinate near the circles and continued across them.
-/

open Filter Function Set TauCeti Topology
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Bicollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder

private theorem annularCollarInterpolate_on_strip
    {u d : Cylinder → ℝ} {a m r R : ℝ} (ha : 0 < a) (ham : a < m)
    (hr : 0 < r)
    (hu : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ u ((univ : Set Circle) ×ˢ Ioo 0 R))
    (huRange : ∀ w t, t ∈ Ioo 0 R → u (w, t) < 1)
    (hd : ∀ w t, t ∈ Ioo 0 R →
      HasDerivAt (fun s ↦ u (w, s)) (d (w, t)) t)
    (hbound : ∀ w t, t ∈ Icc 0 R → m ≤ d (w, t) ∧ m * t ≤ u (w, t)) :
    let v (p : Cylinder) := annularCollarInterpolate a (annularCollarCutoff (r / 2) r)
      (fun s ↦ u (p.1, s)) p.2
    ContMDiffOn CylinderModel 𝓘(ℝ) ∞ v ((univ : Set Circle) ×ˢ Ioo (-R) R) ∧
      (∀ w t, t ∈ Ioo (-R) R →
        ∃ e : ℝ, 0 < e ∧ HasDerivAt (fun s ↦ v (w, s)) e t) ∧
      (∀ w t, t ∈ Ioo (-R) R →
        (0 ≤ v (w, t) ↔ 0 ≤ t) ∧ (v (w, t) = 0 ↔ t = 0) ∧ v (w, t) < 1) ∧
      (∀ w t, t ≤ r / 2 → v (w, t) = a * t) ∧
      ∀ w t, r ≤ t → v (w, t) = u (w, t) := by
  dsimp only
  let χ := annularCollarCutoff (r / 2) r
  let v (p : Cylinder) := annularCollarInterpolate a χ (fun s ↦ u (p.1, s)) p.2
  have hcut : r / 2 < r := by linarith
  have hlin (p : Cylinder) (hp : p.2 ≤ r / 2) : v p = a * p.2 := by
    simp [v, χ, annularCollarInterpolate, annularCollarCutoff_zero hcut hp]
  have hagree (p : Cylinder) (hp : r ≤ p.2) : v p = u p := by
    simp [v, χ, annularCollarInterpolate, annularCollarCutoff_one hcut hp]
  have hcutSmooth : ContMDiff CylinderModel 𝓘(ℝ) ∞ (χ ∘ Prod.snd : Cylinder → ℝ) :=
    (annularCollarCutoff_contDiff (r / 2) r).contMDiff.comp contMDiff_snd
  have hlinearSmooth : ContMDiff CylinderModel 𝓘(ℝ) ∞ (fun p : Cylinder ↦ a * p.2) :=
    contMDiff_const.mul contMDiff_snd
  have hposOpen : IsOpen ((univ : Set Circle) ×ˢ Ioo (0 : ℝ) R) :=
    isOpen_univ.prod isOpen_Ioo
  have hvPos : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ v ((univ : Set Circle) ×ˢ Ioo 0 R) :=
    ((contMDiff_const.sub hcutSmooth).contMDiffOn.mul hlinearSmooth.contMDiffOn).add
      (hcutSmooth.contMDiffOn.mul hu)
  have hdiff (t : ℝ) : DifferentiableAt ℝ χ t :=
    (annularCollarCutoff_contDiff (r / 2) r).differentiable (by simp) t
  refine ⟨?_, ?_, ?_, fun w t ht ↦ hlin (w, t) ht, fun w t ht ↦ hagree (w, t) ht⟩
  · intro p hp
    by_cases h : 0 < p.2
    · exact (hvPos.contMDiffAt (hposOpen.mem_nhds ⟨mem_univ _, h, hp.2.2⟩)).contMDiffWithinAt
    · have hp' : p.2 ∈ Iio (r / 2) := by
        change p.2 < r / 2
        linarith
      have hnear : ∀ᶠ q : Cylinder in 𝓝 p, q.2 ∈ Iio (r / 2) :=
        (continuous_snd.continuousAt : ContinuousAt Prod.snd p).eventually
          (isOpen_Iio.mem_nhds hp')
      exact ((hlinearSmooth.contMDiffAt (x := p)).congr_of_eventuallyEq
        (hnear.mono fun q hq ↦ hlin q (le_of_lt hq))).contMDiffWithinAt
  · intro w t ht
    by_cases h : 0 < t
    · have ht' : t ∈ Ioo 0 R := ⟨h, ht.2⟩
      obtain ⟨hdm, hmul⟩ := hbound w t ⟨h.le, ht.2.le⟩
      have hvDeriv := hasDerivAt_annularCollarInterpolate (a := a)
        (hdiff t).hasDerivAt (hd w t ht')
      exact ⟨_, deriv_annularCollarInterpolate_pos (annularCollarCutoff_mem_Icc _ _ _)
        (annularCollarCutoff_monotone hcut) (hdiff t) ha ham h.le hmul (hd w t ht') hdm,
        hvDeriv.differentiableAt.hasDerivAt⟩
    · have ht' : t ∈ Iio (r / 2) := by
        change t < r / 2
        linarith
      refine ⟨a, ha, ?_⟩
      have hh : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hnear : ∀ᶠ s in 𝓝 t, s ∈ Iio (r / 2) := isOpen_Iio.mem_nhds ht'
      exact hh.congr_of_eventuallyEq (hnear.mono fun s hs ↦ hlin (w, s) (le_of_lt hs))
  · intro w t ht
    by_cases h : 0 < t
    · have hmt := (hbound w t ⟨h.le, ht.2.le⟩).2
      have hat : a * t ≤ u (w, t) :=
        (mul_le_mul_of_nonneg_right ham.le h.le).trans hmt
      obtain ⟨hlo, hhi⟩ := annularCollarInterpolate_bounds
        (a := a) (u := fun s ↦ u (w, s)) (annularCollarCutoff_mem_Icc (r / 2) r t) hat
      have hp : 0 < v (w, t) := (mul_pos ha h).trans_le hlo
      exact ⟨iff_of_true hp.le h.le, iff_of_false hp.ne' h.ne',
        hhi.trans_lt (huRange w t ⟨h, ht.2⟩)⟩
    · have hle : t ≤ 0 := le_of_not_gt h
      change (0 ≤ v (w, t) ↔ 0 ≤ t) ∧ (v (w, t) = 0 ↔ t = 0) ∧ v (w, t) < 1
      rw [hlin (w, t) (by linarith : t ≤ r / 2)]
      exact ⟨mul_nonneg_iff_of_pos_left ha,
        ⟨fun hzero ↦ (mul_eq_zero.mp hzero).resolve_left ha.ne', fun hzero ↦ by
          rw [hzero, mul_zero]⟩, (mul_nonpos_of_nonneg_of_nonpos ha.le hle).trans_lt zero_lt_one⟩

private def inwardAnnularDepth (b : Bool → Bicollar) (u : Cylinder → ℝ)
    (i : Bool) (p : Cylinder) : ℝ :=
  if i then 1 - u (b i p) else u (b i p)

private theorem mem_interior_of_collar_pos {K : Set Cylinder} {b : Bicollar}
    (hs : b.source = univ) (hside : ∀ x ∈ b.target, x ∈ K ↔ 0 ≤ (b.symm x).2)
    {w : Circle} {t : ℝ} (ht : 0 < t) : b (w, t) ∈ interior K := by
  have hb : IsOpenEmbedding b := b.toOpenPartialHomeomorph.isOpenEmbedding hs
  let P := (univ : Set Circle) ×ˢ Ioi (0 : ℝ)
  have hP : IsOpen P := isOpen_univ.prod isOpen_Ioi
  apply interior_maximal (t := b '' P) _ (hb.isOpenMap _ hP) ⟨(w, t), ⟨mem_univ _, ht⟩, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  have hps : p ∈ b.source := hs ▸ mem_univ _
  apply (hside _ (b.map_source hps)).2
  have he : b.symm (b p) = p := b.left_inv hps
  rw [he]
  exact hp.2.le

private theorem exists_inwardAnnularDepth_interpolants
    {K : Set Cylinder} (b : Bool → Bicollar) (hs : ∀ i, (b i).source = univ)
    (hside : ∀ i x, x ∈ (b i).target → (x ∈ K ↔ 0 ≤ ((b i).symm x).2))
    {u : Cylinder → ℝ}
    (hcontinuous : ContinuousOn u K)
    (hu : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ u (interior K))
    (huRange : MapsTo u (interior K) (Ioo 0 1))
    (hzero : ∀ i w, u (b i (w, 0)) = if i then 1 else 0)
    {S : ℝ} (hS : 0 < S) (d : Bool → Cylinder → ℝ)
    (hdcont : ∀ i, ContinuousOn (d i) ((univ : Set Circle) ×ˢ Icc 0 S))
    (hdzero : ∀ i w, 0 < d i (w, 0))
    (hd : ∀ i w t, t ∈ Ioo 0 S →
      HasDerivAt (fun s ↦ inwardAnnularDepth b u i (w, s)) (d i (w, t)) t) :
    ∃ r R a : ℝ, 0 < r ∧ r < R ∧ 0 < a ∧
      ∃ v : Bool → Cylinder → ℝ,
        (∀ i, ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (v i)
          ((univ : Set Circle) ×ˢ Ioo (-R) R)) ∧
        (∀ i w t, t ∈ Ioo (-R) R →
          ∃ e : ℝ, 0 < e ∧ HasDerivAt (fun s ↦ v i (w, s)) e t) ∧
        (∀ i w t, t ∈ Ioo (-R) R →
          (0 ≤ v i (w, t) ↔ 0 ≤ t) ∧ (v i (w, t) = 0 ↔ t = 0) ∧ v i (w, t) < 1) ∧
        (∀ i w t, t ≤ r / 2 → v i (w, t) = a * t) ∧
        ∀ i w t, r ≤ t → u (b i (w, t)) = if i then 1 - v i (w, t) else v i (w, t) := by
  have hb (i : Bool) : IsOpenEmbedding (b i) :=
    (b i).toOpenPartialHomeomorph.isOpenEmbedding (hs i)
  have hbK (i : Bool) (w : Circle) {t : ℝ} (ht : 0 ≤ t) : b i (w, t) ∈ K := by
    have hmem : (w, t) ∈ (b i).source := hs i ▸ mem_univ _
    apply (hside i _ ((b i).map_source hmem)).2
    have he : (b i).symm (b i (w, t)) = (w, t) := (b i).left_inv hmem
    rwa [he]
  have hiZero (i : Bool) (w : Circle) : inwardAnnularDepth b u i (w, 0) = 0 := by
    cases i <;> simp [inwardAnnularDepth, hzero]
  have hiCont (i : Bool) (w : Circle) :
      ContinuousOn (fun t ↦ inwardAnnularDepth b u i (w, t)) (Icc 0 S) := by
    have hf : Continuous (fun t : ℝ ↦ b i (w, t)) :=
      (hb i).continuous.comp (continuous_const.prodMk continuous_id)
    have hcomp := hcontinuous.comp hf.continuousOn (fun t ht ↦ hbK i w
      (show t ∈ Icc 0 S from ht).1)
    cases i
    · exact hcomp
    · exact continuousOn_const.sub hcomp
  have hlocal (i : Bool) := exists_annularCollar_inward_deriv_lower_bound hS
    (hdcont i) (hiZero i) (hdzero i) (hiCont i) (hd i)
  obtain ⟨R₀, hR₀, m₀, hm₀, hbound₀⟩ := hlocal false
  obtain ⟨R₁, hR₁, m₁, hm₁, hbound₁⟩ := hlocal true
  let R := min R₀ R₁
  let m := min m₀ m₁
  let r := R / 2
  let a := m / 2
  have hR : 0 < R := lt_min hR₀.1 hR₁.1
  have hRS : R < S := (min_le_left _ _).trans_lt hR₀.2
  have hm : 0 < m := lt_min hm₀ hm₁
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have ha : 0 < a := half_pos hm
  have ham : a < m := half_lt_self hm
  have hbound (i : Bool) (w : Circle) (t : ℝ) (ht : t ∈ Icc 0 R) :
      m ≤ d i (w, t) ∧ m * t ≤ inwardAnnularDepth b u i (w, t) := by
    cases i
    · obtain ⟨hderiv, hvalue⟩ := hbound₀ w t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      exact ⟨(min_le_left _ _).trans hderiv,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1).trans hvalue⟩
    · obtain ⟨hderiv, hvalue⟩ := hbound₁ w t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      exact ⟨(min_le_right _ _).trans hderiv,
        (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1).trans hvalue⟩
  have hmaps (i : Bool) : MapsTo (b i) ((univ : Set Circle) ×ˢ Ioo 0 R) (interior K) :=
    fun _ hp ↦ mem_interior_of_collar_pos (hs i) (hside i) hp.2.1
  have hSmooth (i : Bool) : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (inwardAnnularDepth b u i)
      ((univ : Set Circle) ×ˢ Ioo 0 R) := by
    have hbi := (b i).contMDiffOn_toFun.mono
      (show (univ : Set Circle) ×ˢ Ioo 0 R ⊆ (b i).source from hs i ▸ subset_univ _)
    have hcomp := hu.comp hbi (hmaps i)
    cases i
    · exact hcomp
    · exact contMDiffOn_const.sub hcomp
  have hRange (i : Bool) (w : Circle) (t : ℝ) (ht : t ∈ Ioo 0 R) :
      inwardAnnularDepth b u i (w, t) < 1 := by
    have h := huRange (hmaps i (x := (w, t)) ⟨mem_univ w, ht⟩)
    cases i
    · exact h.2
    · exact sub_lt_self _ h.1
  let v (i : Bool) (p : Cylinder) := annularCollarInterpolate a (annularCollarCutoff (r / 2) r)
    (fun s ↦ inwardAnnularDepth b u i (p.1, s)) p.2
  have hlocal' (i : Bool) :=
    annularCollarInterpolate_on_strip ha ham hr (hSmooth i) (hRange i)
      (fun w t ht ↦ hd i w t ⟨ht.1, ht.2.trans hRS⟩) (hbound i)
  refine ⟨r, R, a, hr, hrR, ha, v, fun i ↦ (hlocal' i).1, fun i ↦ (hlocal' i).2.1,
    fun i ↦ (hlocal' i).2.2.1, fun i ↦ (hlocal' i).2.2.2.1, ?_⟩
  intro i w t ht
  have he := (hlocal' i).2.2.2.2 w t ht
  change v i (w, t) = inwardAnnularDepth b u i (w, t) at he
  rw [he]
  cases i <;> simp [inwardAnnularDepth]

/-- Given a closed annulus `K`, two disjoint bicollars, a smooth regular interior depth `u` with
values in `(0, 1)` and boundary values `0` and `1`, and continuous inward normal derivatives
positive at each boundary circle, collar interpolation extends `u` to a regular smooth depth on an
open neighborhood of `K` that is affine across both boundary circles and has `K` as its exact
closed `[0, 1]` band (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_regularDepth_of_inwardDerivatives
    {K : Set Cylinder} (hK : IsClosed K)
    (b : Bool → Bicollar) (hs : ∀ i, (b i).source = univ)
    (hdis : Disjoint (b false).target (b true).target)
    (hfront : frontier K ⊆ range (fun w : Circle ↦ b false (w, 0)) ∪
      range (fun w : Circle ↦ b true (w, 0)))
    (hside : ∀ i x, x ∈ (b i).target → (x ∈ K ↔ 0 ≤ ((b i).symm x).2))
    {u : Cylinder → ℝ} (hcontinuous : ContinuousOn u K)
    (hu : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ u (interior K))
    (huRange : MapsTo u (interior K) (Ioo 0 1))
    (huregular : ∀ x ∈ interior K, mfderiv CylinderModel 𝓘(ℝ) u x ≠ 0)
    (hzero : ∀ i w, u (b i (w, 0)) = if i then 1 else 0)
    {S : ℝ} (hS : 0 < S) (d : Bool → Cylinder → ℝ)
    (hdcont : ∀ i, ContinuousOn (d i) ((univ : Set Circle) ×ˢ Icc 0 S))
    (hdzero : ∀ i w, 0 < d i (w, 0))
    (hd : ∀ i w t, t ∈ Ioo 0 S →
      HasDerivAt (fun s ↦ if i then 1 - u (b i (w, s)) else u (b i (w, s)))
        (d i (w, t)) t) :
    ∃ (O : TopologicalSpace.Opens Cylinder) (depth : C^∞⟮CylinderModel, O; 𝓘(ℝ), ℝ⟯)
        (r a : ℝ),
      K ⊆ (O : Set Cylinder) ∧
      Subtype.val '' (depth ⁻¹' Icc 0 1) = K ∧
      (∀ i : Bool, Subtype.val '' (depth ⁻¹' {if i then 1 else 0}) =
        range (fun w : Circle ↦ b i (w, 0))) ∧
      (∀ x : O, mfderiv CylinderModel 𝓘(ℝ) depth x ≠ 0) ∧ 0 < r ∧ 0 < a ∧
      (∀ i (w : Circle) t, t ∈ Ioo (-(r / 2)) (r / 2) → ∃ hx : b i (w, t) ∈ O,
        depth ⟨b i (w, t), hx⟩ = if i then 1 - a * t else a * t) ∧
      ∀ x : O, x.val ∈ interior K →
        (∀ i : Bool, x.val ∉ b i '' ((univ : Set Circle) ×ˢ Icc 0 r)) → depth x = u x := by
  obtain ⟨r, R, a, hr, hrR, ha, v, hv, hvderiv, hvvalues, hlin, hagree⟩ :=
    exists_inwardAnnularDepth_interpolants b hs hside hcontinuous hu huRange hzero hS d
      hdcont hdzero hd
  obtain ⟨O, depth, hKO, hband, hend, hregular, hcollar, hstay⟩ :=
    exists_sideAnnulus_gluedRegularDepth hK b hs hdis hfront hside u hu huRange huregular
      hr hrR v hv hvderiv hvvalues (fun i w t ht ↦ hagree i w t ht.1.le)
  refine ⟨O, depth, r, a, hKO, hband, hend, hregular, hr, ha, ?_, hstay⟩
  intro i w t ht
  have hr' : r / 2 < R := (half_lt_self hr).trans hrR
  obtain ⟨hx, hdepth⟩ := hcollar i w t ⟨(neg_lt_neg hr').trans ht.1, ht.2.trans hr'⟩
  exact ⟨hx, by rw [hdepth, hlin i w t ht.2.le]⟩

/-- Given a compact topological annulus `K` parametrized by `F : Circle × I ≃ₜ K` with smooth
embedded boundary circles `f, g`, a continuous depth `u` that is smooth and regular on `interior K`
with values in `(0, 1)` and boundary values `0` and `1`, and continuous inward derivatives positive
at both boundary circles for every pair of inward bicollars, there exists an open neighborhood `O`
of `K` and a smooth submersion `depth : C^∞(O, ℝ)` whose closed `[0, 1]` band is compact with image
`K` and whose `0` and `1` levels have images `range f` and `range g`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_regularDepth
    {K : Set Cylinder} (F : (Circle × I) ≃ₜ K) (f g : CylinderEmbedding)
    (hf : ∀ w, (F (w, 0)).val = f w) (hg : ∀ w, (F (w, 1)).val = g w)
    {u : Cylinder → ℝ} (hcontinuous : ContinuousOn u K)
    (hu : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ u (interior K))
    (huRange : MapsTo u (interior K) (Ioo 0 1))
    (huregular : ∀ x ∈ interior K, mfderiv CylinderModel 𝓘(ℝ) u x ≠ 0)
    (hzero : ∀ w, u (f w) = 0) (hone : ∀ w, u (g w) = 1)
    (hderivatives : ∀ b : Bool → Bicollar, (∀ i, (b i).source = univ) →
      (∀ i w, b i (w, 0) = if i then g w else f w) →
      (∀ i x, x ∈ (b i).target → (x ∈ K ↔ 0 ≤ ((b i).symm x).2)) →
      ∃ S > 0, ∃ d : Bool → Cylinder → ℝ,
        (∀ i, ContinuousOn (d i) ((univ : Set Circle) ×ˢ Icc 0 S)) ∧
        (∀ i w, 0 < d i (w, 0)) ∧
        ∀ i w t, t ∈ Ioo 0 S →
          HasDerivAt (fun s ↦ if i then 1 - u (b i (w, s)) else u (b i (w, s)))
            (d i (w, t)) t) :
    ∃ (O : TopologicalSpace.Opens Cylinder) (depth : C^∞⟮CylinderModel, O; 𝓘(ℝ), ℝ⟯),
      K ⊆ (O : Set Cylinder) ∧ Subtype.val '' (depth ⁻¹' Icc 0 1) = K ∧
      IsCompact (depth ⁻¹' Icc 0 1) ∧
      Subtype.val '' (depth ⁻¹' {0}) = range f ∧ Subtype.val '' (depth ⁻¹' {1}) = range g ∧
      ∀ x : O, mfderiv CylinderModel 𝓘(ℝ) depth x ≠ 0 := by
  have hK : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  obtain ⟨b₀, b₁, hs₀, hs₁, hdis, hz₀, hz₁, hside₀, hside₁⟩ :=
    exists_sideAnnulus_inwardBicollars F f g hf hg
  let b (i : Bool) := if i then b₁ else b₀
  have hs (i : Bool) : (b i).source = univ := by
    cases i <;> simp [b, hs₀, hs₁]
  have hb (i : Bool) (w : Circle) : b i (w, 0) = if i then g w else f w := by
    cases i <;> simp [b, hz₀, hz₁]
  have hside (i : Bool) (x : Cylinder) (hx : x ∈ (b i).target) :
      x ∈ K ↔ 0 ≤ ((b i).symm x).2 := by
    cases i
    · exact hside₀ x hx
    · exact hside₁ x hx
  have hfront : frontier K ⊆ range (fun w : Circle ↦ b false (w, 0)) ∪
      range (fun w : Circle ↦ b true (w, 0)) := by
    simpa [hf, hg, hb] using (frontier_sideAnnulus F).subset
  have hu0 (i : Bool) (w : Circle) : u (b i (w, 0)) = if i then 1 else 0 := by
    cases i <;> simp [hb, hzero, hone]
  obtain ⟨S, hS, d, hdc, hdz, hd⟩ := hderivatives b hs hb hside
  obtain ⟨O, depth, -, -, hKO, hband, hend, hregular, -⟩ :=
    exists_sideAnnulus_regularDepth_of_inwardDerivatives hK.isClosed b hs hdis hfront hside
      hcontinuous hu huRange huregular hu0 hS d hdc hdz hd
  refine ⟨O, depth, hKO, hband, Subtype.isCompact_iff.mpr (hband ▸ hK), ?_, ?_, hregular⟩
  · simpa [hb] using hend false
  · simpa [hb] using hend true

end ExoticS4.KnotBar.Satellite
