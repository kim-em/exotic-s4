/-
Common transverse graph cuts fixed near a protected boundary (F l.692–706).
-/
module

public import ExoticS4.Lib.Movie.CommonLowerCut
public import ExoticS4.Lib.Movie.RelativeCutExistence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Relative common cuts

Blend a smooth lower approximation of two graph cuts with their common
height on the collar where they agree. A cutoff squared makes the first
derivative unchanged at every pinned point. Relative transversality can
therefore choose a small strictly downward perturbation on the moving part.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.OrderedCutCylinder

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem regular_at_pinned {f k d : M → ℝ} {x : M} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hd : ContMDiff I 𝓘(ℝ) ∞ d) (hz : k x = 0)
    (h : IsRegularPoint I 𝓘(ℝ) f x) :
    IsRegularPoint I 𝓘(ℝ) (f + k * (k * d)) x := by
  rw [isRegularPoint_iff_mvfderiv_ne_zero] at h ⊢
  rw [mvfderiv_add ((hf x).mdifferentiableAt (by simp))
    (((hk.mul (hk.mul hd)) x).mdifferentiableAt (by simp)),
    mvfderiv_mul ((hk x).mdifferentiableAt (by simp))
      (((hk.mul hd) x).mdifferentiableAt (by simp))]
  simpa only [Pi.mul_apply, hz, zero_mul, zero_smul, add_zero] using h

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M]
  {V J Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace J]
  {IY : ModelWithCorners ℝ V J} [TopologicalSpace Y] [ChartedSpace J Y]

/-- Restrict the motion of the common lower graph by a smooth cutoff.
Where its value is zero both heights and the original regularity are
retained. Where it is positive the graph lies strictly below both cuts.
The full compact forbidden set stays clear (F l.698–706). -/
theorem exists_pinned_lower_cut {f g χ : Y → ℝ} (hf : ContMDiff IY 𝓘(ℝ) ∞ f)
    (hg : ContMDiff IY 𝓘(ℝ) ∞ g) (hχ : ContMDiff IY 𝓘(ℝ) ∞ χ)
    (rangeχ : ∀ z, χ z ∈ Icc 0 1) (agree : ∀ z, χ z < 1 → f z = g z)
    {y : M → Y} {t : M → ℝ} (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    (fixed : ∀ x, χ (y x) = 0 → t x = f (y x) →
      IsRegularPoint I 𝓘(ℝ) (fun u => t u - f (y u)) x)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    ∃ q : Y → ℝ, ContMDiff IY 𝓘(ℝ) ∞ q ∧
      IsRegularValue I 𝓘(ℝ) (fun x => t x - q (y x)) 0 ∧
      (∀ p ∈ K, p.2 ≠ q p.1) ∧ EqOn q f {z | χ z = 0} ∧
      ∀ z, min (f z) (g z) - padding < q z ∧ q z ≤ min (f z) (g z) ∧
        (0 < χ z → q z < min (f z) (g z)) := by
  obtain ⟨r, hr, clear⟩ := exists_clear_square hf.continuous hg.continuous hK h₁ h₂
  let ε := min r padding / 2
  have he : 0 < ε := half_pos (lt_min hr hpad)
  have her : ε < r := (half_lt_self (lt_min hr hpad)).trans_le (min_le_left _ _)
  have hep : ε < padding := (half_lt_self (lt_min hr hpad)).trans_le (min_le_right _ _)
  let s z := lowerProfile ε (f z) (g z)
  have hs : ContMDiff IY 𝓘(ℝ) ∞ s := contMDiff_lowerProfile hf hg he
  let b := t - f ∘ y
  let k := χ ∘ y
  let d := (f - s) ∘ y
  have hb : ContMDiff I 𝓘(ℝ) ∞ b := ht.sub (hf.comp hy)
  have hk : ContMDiff I 𝓘(ℝ) ∞ k := hχ.comp hy
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := (hf.sub hs).comp hy
  have dense := dense_relativeRegularCuts (b + k * (k * d)) (k * k)
    (hb.add (hk.mul (hk.mul hd))) (hk.mul hk) (fun x => mul_self_nonneg (k x))
    (fun x hz hzero => by
      have h0 : k x = 0 := mul_self_eq_zero.mp hz
      apply regular_at_pinned hb hk hd h0
      have heq : b x = 0 := by
        simpa only [Pi.add_apply, Pi.mul_apply, h0, zero_mul, add_zero] using hzero
      exact fixed x h0 (sub_eq_zero.mp heq))
  obtain ⟨a, ha, ha₀, haε⟩ := dense.exists_between (half_pos he)
  let q z := f z - χ z * (χ z * (f z - s z)) - χ z * χ z * a
  have form (z : Y) : q z = min (f z) (g z) -
      (χ z * χ z) * (min (f z) (g z) - s z + a) := by
    by_cases hz : χ z = 1
    · simp only [q, hz, one_mul]; ring
    · rw [← agree z (lt_of_le_of_ne (rangeχ z).2 hz), min_self]
      dsimp only [q]; ring
  have bounds (z : Y) : min (f z) (g z) - ε < q z ∧ q z ≤ min (f z) (g z) ∧
      (0 < χ z → q z < min (f z) (g z)) := by
    obtain ⟨hl, hu⟩ := lowerProfile_bounds he (f z) (g z)
    change min (f z) (g z) - ε / 2 ≤ s z at hl
    change s z < min (f z) (g z) at hu
    have hpos : 0 < min (f z) (g z) - s z + a := by linarith
    have cap : χ z * χ z ≤ 1 :=
      (mul_le_of_le_one_right (rangeχ z).1 (rangeχ z).2).trans (rangeχ z).2
    rw [form]
    exact ⟨by linarith [mul_le_of_le_one_left hpos.le cap],
      sub_le_self _ (mul_nonneg (mul_self_nonneg _) hpos.le),
      fun h => sub_lt_self _ (mul_pos (mul_pos h h) hpos)⟩
  refine ⟨q, (hf.sub (hχ.mul (hχ.mul (hf.sub hs)))).sub ((hχ.mul hχ).mul contMDiff_const),
    ?_, ?_, fun z hz => by simp only [q, show χ z = 0 from hz, zero_mul, sub_zero], ?_⟩
  · have same : (fun x => t x - q (y x)) =
        fun x => (b + k * (k * d)) x + (k * k) x * a := by
      funext x
      dsimp [q, b, k, d]
      ring
    exact same ▸ ha
  · intro p hp
    let c := q p.1 - min (f p.1) (g p.1)
    have hc : |c| < r := abs_lt.mpr ⟨by dsimp [c]; linarith [(bounds p.1).1],
      by dsimp [c]; linarith [(bounds p.1).2.1]⟩
    simpa only [lowerProfile_zero, c, add_sub_cancel] using
      clear 0 c (by simpa only [abs_zero] using hr) hc p hp
  · exact fun z => ⟨by linarith [(bounds z).1], (bounds z).2⟩


/-- Given a closed protected boundary inside an open collar on which the
two cuts agree and are transverse, choose the cutoff as well. The result
has the original graph on a neighbourhood of the protected set and has
positive strip width everywhere outside the collar (F l.698–706). -/
theorem exists_common_cut_fixed_near [FiniteDimensional ℝ V] [IsManifold IY ∞ Y]
    [T2Space Y] [NormalSpace Y] [SigmaCompactSpace Y] {C U : Set Y}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    {f g : Y → ℝ} (hf : ContMDiff IY 𝓘(ℝ) ∞ f) (hg : ContMDiff IY 𝓘(ℝ) ∞ g)
    (agree : EqOn f g U) {y : M → Y} {t : M → ℝ}
    (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    (regular : ∀ x, y x ∈ U → t x = f (y x) →
      IsRegularPoint I 𝓘(ℝ) (fun u => t u - f (y u)) x)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    ∃ q : Y → ℝ, ContMDiff IY 𝓘(ℝ) ∞ q ∧
      IsRegularValue I 𝓘(ℝ) (fun x => t x - q (y x)) 0 ∧ (∀ p ∈ K, p.2 ≠ q p.1) ∧
      (∀ᶠ z in 𝓝ˢ C, q z = f z ∧ q z = g z) ∧
      ∀ z, min (f z) (g z) - padding < q z ∧ q z ≤ min (f z) (g z) ∧
        (z ∉ U → q z < min (f z) (g z)) := by
  obtain ⟨χ, hzero, hone, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IY
    (n := ⊤) hC hU.isClosed_compl (Set.disjoint_left.mpr fun z hz => fun hn => hn (hCU hz))
  have oneOutside (z : Y) (hz : z ∉ U) : χ z = 1 := hone.self_of_nhdsSet z hz
  have inside (z : Y) (hz : χ z < 1) : z ∈ U :=
    by_contra fun h => (lt_irrefl (1 : ℝ)) ((oneOutside z h) ▸ hz)
  obtain ⟨q, hq, hr, hc, hp, hbounds⟩ := exists_pinned_lower_cut hf hg χ.contMDiff hχ
    (fun z hz => agree (inside z hz)) hy ht
    (fun x hx => regular x (inside _ (hx.trans_lt zero_lt_one))) hK h₁ h₂ hpad
  refine ⟨q, hq, hr, hc, ?_, fun z => ⟨(hbounds z).1, (hbounds z).2.1,
    fun hz => (hbounds z).2.2 ((oneOutside z hz) ▸ zero_lt_one)⟩⟩
  filter_upwards [hzero] with z hz
  exact ⟨hp hz, (hp hz).trans (agree (inside z (hz.trans_lt zero_lt_one)))⟩

/-- With weakly ordered heights the normalized strip still covers the
whole closed physical strip. At a pin its time fiber collapses to the
single physical point (F l.698–706). -/
theorem image_place_of_le {Y : Type} {f g : Y → ℝ} (hle : ∀ z, f z ≤ g z) (B : Set Y) :
    place f g '' (B ×ˢ Icc 0 1) = {p | p.1 ∈ B ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1} := by
  ext p
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact ⟨hy, by dsimp [place]; linarith [mul_nonneg ht.1 (sub_nonneg.mpr (hle y))],
      by dsimp [place]; linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hle y)) ht.2]⟩
  · rintro ⟨hy, hl, hu⟩
    rcases (hle p.1).eq_or_lt with h | h
    · exact ⟨(p.1, 0), ⟨hy, le_rfl, zero_le_one⟩,
        (place_zero f g _).trans (Prod.ext rfl (hl.antisymm (hu.trans_eq h.symm)))⟩
    · let t := (p.2 - f p.1) / (g p.1 - f p.1)
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
        (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hu _)⟩
      exact ⟨(p.1, t), ⟨hy, ht⟩, Prod.ext rfl (by
        dsimp [place, t]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]; ring)⟩

/-- The pullback of the physical sheet over a pinned side is exactly the
constant-in-time side band, including the full framing (F l.698–706). -/
theorem surface_side_fixed {Y W B : Type} (S : SurfaceData W) (embed : Y × ℝ → W)
    (f g : Y → ℝ) (side : B → Y) (fixed : ∀ b, f (side b) = g (side b)) :
    (surface S embed f g).pullback (fun p : B × unitInterval => (side p.1, p.2)) =
      S.pullback (fun p : B × unitInterval => embed (side p.1, f (side p.1))) :=
  congrArg S.pullback (funext fun p => congrArg embed (Prod.ext rfl (by simp [place, ← fixed])))


/-- In local base coordinates the normalized strip pulls back a regular
framing to a regular framing even at zero width. At a pin one needs the
restriction of the framing to the common end graph to be a submersion
there, precisely the transverse endpoint condition (F l.692–706). -/
theorem surjective_framing_place {A N : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {f g : A → ℝ} (hle : ∀ z, f z ≤ g z)
    {p : A × ℝ} (hf : DifferentiableAt ℝ f p.1) (hg : DifferentiableAt ℝ g p.1)
    {L : A × ℝ → N} (hL : DifferentiableAt ℝ L (place f g p))
    (ambient : Function.Surjective (fderiv ℝ L (place f g p)))
    (endRank : f p.1 = g p.1 → Function.Surjective
      (fderiv ℝ (fun z => L (z, f z)) p.1)) :
    Function.Surjective (fderiv ℝ (L ∘ place f g) p) := by
  let k := g - f
  let b := fderiv ℝ f p.1
  let d := fderiv ℝ k p.1
  have hk : DifferentiableAt ℝ k p.1 := hg.sub hf
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (E := A) (F := ℝ) (p := p)
  have ht' := hasFDerivAt_snd (𝕜 := ℝ) (E := A) (F := ℝ) (p := p)
  have hplace := ht.prodMk ((hf.hasFDerivAt.comp p ht).add
    (ht'.mul (hk.hasFDerivAt.comp p ht)))
  have deriv (v : A × ℝ) : fderiv ℝ (place f g) p v =
      (v.1, b v.1 + (p.2 * d v.1 + k p.1 * v.2)) :=
    congrArg (fun T : (A × ℝ) →L[ℝ] A × ℝ => T v) hplace.fderiv
  rw [fderiv_comp p hL (show DifferentiableAt ℝ (place f g) p from hplace.differentiableAt)]
  rcases (hle p.1).eq_or_lt with he | hlt
  · have hk₀ : k p.1 = 0 := sub_eq_zero.mpr he.symm
    have hmin : IsLocalMin k p.1 := .of_forall fun z => hk₀ ▸ sub_nonneg.mpr (hle z)
    have hd : d = 0 := hmin.fderiv_eq_zero
    have hp : place f g p = (p.1, f p.1) := Prod.ext rfl (by simp [place, he])
    have hL' : DifferentiableAt ℝ L (p.1, f p.1) := hp ▸ hL
    have hgraph := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk hf.hasFDerivAt
    intro n
    obtain ⟨v, hv⟩ := endRank he n
    refine ⟨(v, 0), ?_⟩
    rw [ContinuousLinearMap.comp_apply, deriv, hd, hk₀, hp]
    simpa only [zero_apply, mul_zero, zero_mul, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, b] using
      ((congrArg (fun T : A →L[ℝ] N => T v) (hL'.hasFDerivAt.comp p.1 hgraph).fderiv).symm.trans hv)
  · apply ambient.comp
    rintro ⟨v, s⟩
    refine ⟨(v, (s - b v - p.2 * d v) / k p.1), (deriv _).trans ?_⟩
    exact Prod.ext rfl (by
      dsimp only
      rw [mul_comm (k p.1), div_mul_cancel₀ _ (show k p.1 ≠ 0 from (sub_pos.mpr hlt).ne')]
      ring)


/-- At a pinned side of a ball-free placed strip the normal tube, collapse
and every point of the original integral Thom path are stationary in
strip time (F l.223–228, 698–706). -/
theorem lift_at_pin {X : ClosedSmooth4} {o : X.Orientation} {H : FramedLink → Type}
    {c : SurfaceData X} {Y : Type} [TopologicalSpace Y] (F : Filling H X o c) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (embed : C(Y × ℝ, X)) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (clear : ∀ p : Y × unitInterval, embed (place f g (p.1, p.2)) ∈ F.Exterior)
    {z : Y} (pin : f z = g z) (s u : unitInterval) :
    let R := lift F L embed f g hf hg clear
    ((z, s) ∈ R.tube ↔ (z, 0) ∈ R.tube) ∧ R.collapse (z, s) = R.collapse (z, 0) ∧
      R.path (u, (z, s)) = R.path (u, (z, 0)) := by
  let e := includeExterior F embed f g hf hg clear
  have eqv : e (z, s) = e (z, 0) := Subtype.ext (congrArg embed (Prod.ext rfl (by
    change f z + (s : ℝ) * (g z - f z) = f z + ((0 : unitInterval) : ℝ) * (g z - f z)
    rw [pin, sub_self, mul_zero, mul_zero])))
  exact ⟨(congrArg (· ∈ L.tube) eqv).to_iff, congrArg L.collapse eqv,
    congrArg (fun v => L.path (u, v)) eqv⟩

end ExoticS4.Movie.OrderedCutCylinder
