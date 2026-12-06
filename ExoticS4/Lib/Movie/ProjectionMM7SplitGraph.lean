module

public import ExoticS4.Lib.Movie.ProjectionMM7FramedNormalization
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Split branch graphs and the framed MM7 height chart

F lines 596–601, Bar-Natan Fig. 12. In a squared signed-depth chart the
remaining planar coordinate has the form `A(t,s,ξ) + u B(t,s,ξ)`, with
`ξ = u²`. A transverse height derivative of the odd coefficient constructs
the double-curve height and its nonvanishing smooth factor. A planar chart
on the projected sheets extends to a shear preserving the full graph normals.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionBranch.MM7.SplitGraph

open Filter Set TauCeti
open scoped ContDiff Topology

/-- Movie height, outer parameter and squared signed depth. -/
abbrev Base := ℝ × (ℝ × ℝ)

/-- Average height derivative between the zero graph and an arbitrary level. -/
def factor (B : Base → ℝ) (h : ℝ × ℝ → ℝ) (z : Base) : ℝ :=
  hadamardFactor B (h z.2, z.2) z (1, 0)

/-- Division by the height difference also holds on the zero graph. -/
theorem factor_eq {B : Base → ℝ} (hB : ContDiff ℝ ∞ B) (h : ℝ × ℝ → ℝ) (z : Base) :
    B z - B (h z.2, z.2) = (z.1 - h z.2) * factor B h z := by
  have hd : z - (h z.2, z.2) = (z.1 - h z.2) • ((1, 0) : Base) := by ext <;> simp
  rw [ContDiff.sub_eq_hadamardFactor_apply B (hB.of_le (by simp)), hd, map_smul]
  rfl

/-- Height transversality produces the actual reduced height graph and local
unit. The signed double equation and the factorization hold on a common open germ. -/
theorem exists_height_factor {B : Base → ℝ} (hB : ContDiff ℝ ∞ B) (h0 : B 0 = 0)
    (htrans : fderiv ℝ B 0 (1, 0) ≠ 0) :
    ∃ h : ℝ × ℝ → ℝ, h 0 = 0 ∧
      ContDiff ℝ ∞ h ∧
      ∀ᶠ z : Base in 𝓝 0, ContDiffAt ℝ ∞ (factor B h) z ∧ factor B h z ≠ 0 ∧
        B z = (z.1 - h z.2) * factor B h z := by
  let a := fderiv ℝ B 0 (1, 0)
  let ℓ := a⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have ha : ℓ (fderiv ℝ B 0 (1, 0)) = 1 := by simp [ℓ, a, htrans]
  obtain ⟨g, V, hV, hmem, hg, hg0, _, hroot, _⟩ :=
    hB.contDiffOn.exists_isOpen_contDiffOn_implicitParameter (O := univ) isOpen_univ
      (Set.mem_univ (0 : Base)) (by simp) (hB.differentiable (by simp) 0).hasFDerivAt h0 ℓ ha
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ V := hV.mem_nhds hmem
  obtain ⟨h, hh, _, _, _, heq⟩ := hg.exists_contDiff_eventuallyEq_on_isCompact
    (isCompact_singleton (x := (0 : ℝ × ℝ))) hV (singleton_subset_iff.mpr hmem)
  have he := heq 0 (mem_singleton 0)
  have hcenter : h 0 = 0 := he.self_of_nhds.trans hg0
  have hf : ContDiff ℝ ∞ (factor B h) :=
    ((hB.contDiff_hadamardFactor_uncurry B).comp
      (((hh.comp contDiff_snd).prodMk contDiff_snd).prodMk contDiff_id)).clm_apply contDiff_const
  have hf0 : factor B h 0 = a := by
    simp only [factor, Prod.snd_zero, hcenter]
    exact DFunLike.congr_fun (hadamardFactor_self B 0) (1, 0)
  have hnon := hf.continuous.continuousAt.eventually_ne (hf0.trans_ne htrans)
  refine ⟨h, hcenter, hh, ?_⟩
  filter_upwards [hnon, continuous_snd.continuousAt (x := (0 : Base)) |>.eventually (hev.and he)]
    with z hn hz
  have hr : B (h z.2, z.2) = 0 := by
    rw [show h z.2 = g z.2 from hz.2]
    simpa [ℓ, a, htrans] using (hroot z.2 hz.1).2
  exact ⟨hf.contDiffAt, hn, by simpa [hr] using factor_eq hB h z⟩

/-- Lateral coordinate of the original sheet at physical height and signed depth. -/
def lateral (A B : Base → ℝ) (s t u : ℝ) : ℝ :=
  A (t, s, u ^ 2) + u * B (t, s, u ^ 2)

/-- Actual four-dimensional split lift, with the original movie height and depth. -/
def lift (A B : Base → ℝ) (s : ℝ) (p : ℝ × ℝ) : HeightGraph.Ambient :=
  ((lateral A B s p.1 p.2, p.2 ^ 2, p.1), p.2)

/-- Ordered graph coordinates of the original framed surface, defined off its locus. -/
def normal (A B : Base → ℝ) (s : ℝ) (z : HeightGraph.Ambient) : ℝ × ℝ :=
  (z.1.1 - lateral A B s z.1.2.2 z.2, z.1.2.1 - z.2 ^ 2)

/-- Interpolate to the ordinary height graph by a lateral shear. At each
stage its inverse negates the shear parameter, including outside the zero set. -/
def shear (v : ℝ) (A B : Base → ℝ) (h : ℝ × ℝ → ℝ) (s : ℝ) (z : HeightGraph.Ambient) :
    HeightGraph.Ambient :=
  let t := z.1.2.2
  let u := z.2
  ((z.1.1 + v * ((t - h (s, u ^ 2)) * u - lateral A B s t u), z.1.2), u)

theorem shear_inverse (v : ℝ) (A B : Base → ℝ) (h : ℝ × ℝ → ℝ)
    (s : ℝ) (z : HeightGraph.Ambient) : shear (-v) A B h s (shear v A B h s z) = z := by
  simp [shear]

/-- At the final shear the full normal functions pull back exactly, and the
existing framed height-graph normalization therefore applies in these coordinates. -/
theorem shear_normal (A B : Base → ℝ) (h : ℝ × ℝ → ℝ) (s : ℝ) (z : HeightGraph.Ambient) :
    HeightGraph.normal (fun p => h (p.1, p.2 ^ 2)) s (shear 1 A B h s z) =
      normal A B s z := by
  simp [normal, shear, HeightGraph.normal]
  ring

/-- The ambient shear sends the real lifted source point to the height graph
without changing its depth or height. -/
theorem shear_lift (A B : Base → ℝ) (h : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) :
    shear 1 A B h s (lift A B s p) = HeightGraph.lift (fun z => h (z.1, z.2 ^ 2)) s p := by
  simp [shear, lift, HeightGraph.lift, HeightGraph.projection]

/-- The independent projected-still map acts on the lateral coordinate alone.
It fixes the second planar coordinate, outer parameter and movie height. -/
def planar (A B : Base → ℝ) (h : ℝ × ℝ → ℝ) (z : Base) (x : ℝ) : ℝ :=
  (x - A z) / factor B h z

/-- The base of the transverse graph has a smooth planar inverse, explicit
also when the signs of all lateral coordinates are reversed. -/
theorem planar_inverse (A B : Base → ℝ) (h : ℝ × ℝ → ℝ) (z : Base)
    (hn : factor B h z ≠ 0) (x : ℝ) :
    A z + factor B h z * planar A B h z x = x := by
  unfold planar
  field_simp
  ring

/-- On both sheets (and at the branch itself) the projected-still comparison
is the projection of the framed ambient shear, whenever the divided factor is a unit. -/
theorem planar_lift {A B : Base → ℝ} {h : ℝ × ℝ → ℝ} (s t u : ℝ)
    (hn : factor B h (t, s, u ^ 2) ≠ 0)
    (he : B (t, s, u ^ 2) = (t - h (s, u ^ 2)) * factor B h (t, s, u ^ 2)) :
    planar A B h (t, s, u ^ 2) (lateral A B s t u) =
      (shear 1 A B h s (lift A B s (t, u))).1.1 := by
  rw [shear_lift]
  simp [planar, lateral, he, HeightGraph.lift, HeightGraph.projection]
  field_simp

/-- The shear varies smoothly in all parameters wherever the reduced height is smooth. -/
theorem smoothAt_shear {A B : Base → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {h : ℝ × ℝ → ℝ} (z : ℝ × ℝ × HeightGraph.Ambient)
    (hh : ContDiffAt ℝ ∞ h (z.2.1, z.2.2.2 ^ 2)) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × HeightGraph.Ambient =>
      shear w.1 A B h w.2.1 w.2.2) z := by
  dsimp [shear, lateral]
  fun_prop (disch := assumption)

/-- All stages of the interpolation descend to planar maps on the projected
sheet. The parameter can be tapered in the shared variables (height, outer time,
squared depth), keeping any prescribed exterior on which it vanishes. -/
theorem projected_shear {A B : Base → ℝ} {h : ℝ × ℝ → ℝ} (v s t u : ℝ)
    (hn : factor B h (t, s, u ^ 2) ≠ 0)
    (he : B (t, s, u ^ 2) = (t - h (s, u ^ 2)) * factor B h (t, s, u ^ 2)) :
    (shear v A B h s (lift A B s (t, u))).1.1 =
      (1 - v) * lateral A B s t u + v * planar A B h (t, s, u ^ 2) (lateral A B s t u) := by
  rw [planar_lift s t u hn he]
  dsimp [shear, lift]
  ring

/-- For a positive transverse unit the projected comparison is an increasing
affine diffeomorphism at every stage, including in a cutoff transition. -/
theorem strictMono_interpolation {A B : Base → ℝ} {h : ℝ × ℝ → ℝ} {z : Base}
    (hp : 0 < factor B h z) {v : ℝ} (hv : v ∈ Icc 0 1) :
    StrictMono (fun x => (1 - v) * x + v * planar A B h z x) := by
  intro x y hxy
  have hs : 0 < (1 - v) + v / factor B h z := by
    rcases eq_or_lt_of_le hv.1 with he | he
    · simp [← he]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) (div_pos he hp)
  have hh := mul_pos hs (sub_pos.mpr hxy)
  unfold planar
  apply sub_pos.mp
  convert hh using 1
  ring


/-- The two noncentral boundary movies can be compared even if the height
derivative of the odd equation vanishes at the exceptional point. The given
reduced graph and nonzero unit are only tested at the actual boundary point. -/
theorem boundary_comparison {A B : Base → ℝ} (hB : ContDiff ℝ ∞ B)
    (h : ℝ × ℝ → ℝ) (s t u : ℝ) (hroot : B (h (s, u ^ 2), s, u ^ 2) = 0)
    (hp : 0 < factor B h (t, s, u ^ 2)) {v : ℝ} (hv : v ∈ Icc 0 1) :
    let z : Base := (t, s, u ^ 2)
    let F := fun x => (1 - v) * x + v * planar A B h z x
    StrictMono F ∧ F (lateral A B s t u) = (shear v A B h s (lift A B s (t, u))).1.1 := by
  refine ⟨strictMono_interpolation hp hv, (projected_shear v s t u hp.ne' ?_).symm⟩
  have he := factor_eq hB h (t, s, u ^ 2)
  change B (t, s, u ^ 2) - B (h (s, u ^ 2), s, u ^ 2) = _ at he
  simpa only [hroot, sub_zero] using he

/-- Independently of any central derivative, a split graph has exactly the
expected signed pairs when its odd coefficient has just the reduced height as a root. -/
theorem projected_double_iff (A B : Base → ℝ) (s t u v : ℝ) (hne : u ≠ v) :
    (lift A B s (t, u)).1 = (lift A B s (t, v)).1 ↔ v = -u ∧ B (t, s, u ^ 2) = 0 := by
  constructor
  · intro e
    have hs : u ^ 2 = v ^ 2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e
    have hv : v = -u := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
      · exact (hne h).elim
      · linarith
    subst v
    have hx : A (t, s, u ^ 2) + u * B (t, s, u ^ 2) =
        A (t, s, u ^ 2) - u * B (t, s, u ^ 2) := by
      simpa [lift, lateral, sub_eq_add_neg] using congrArg (fun z : ℝ × ℝ × ℝ => z.1) e
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu] at hne
    · exact (mul_eq_zero.mp (show u * B (t, s, u ^ 2) = 0 by linarith)).resolve_left hu
  · rintro ⟨rfl, he⟩
    simp [lift, lateral, he]

end ExoticS4.Movie.ProjectionBranch.MM7.SplitGraph
