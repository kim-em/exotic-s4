/-
The four-holed sphere bundle over the pair of pants of paper X, Section 2.1, glued from two
product blocks.
-/
module

public import ExoticS4.Paper.Manifold.OpensGlue
public import ExoticS4.Paper.Manifold.OpenGlueMap
public import ExoticS4.Paper.Manifold.Twist

/-!
# The bundle of four-holed spheres over a pair of pants (paper X, Section 2.1)

Paper X (l.467-475): "Let `F` be the sphere with four open disks removed, drawn as a disk with
inner holes `p, q, y`, in that order, and outer hole `z`. The base is a pair of pants with
positive loops `B, C, A` about its omitted disks. [...] Over the free generators `B, C` prescribe
the positive half-twist `σ₁` of `p, q` and the positive full twist `σ₂²` of `q, y`."

We build the interior of this bundle from two product blocks (Route B of `STATUS.md`).

* Fiber: `ℂ ∖ {-1, 1, 3}`, with holes `p = -1`, `q = 1`, `y = 3` and outer hole `z = ∞`.
* Base: `ℂ ∖ {0, 1}`, with ends `B` at `0`, `C` at `1`, `A` at `∞`. It is covered by
  `baseA = ℂ ∖ ((-∞, 0] ∪ [1, ∞))` and `baseB = {Re w ≠ 1/2} ∖ [0, 1]`, which meet in the four
  open quadrants `{Re w ≠ 1/2, Im w ≠ 0}`.
* Blocks: `blockA = fiber × baseA` and `blockB = fiber × baseB`, open subsets of `ℂ²`.
* Gluing: `(f, w) ∈ blockA` is identified with `(pw (-1) w f, w) ∈ blockB`, where `pw (-1) w` is
  the identity for `Im w > 0`, the inverse of `halfTwist` for `Im w < 0`, `Re w < 1/2`, and
  `fullTwist` itself for `Im w < 0`, `Re w > 1/2`.

Here `halfTwist` is the rotation by `π` about `0` on the disc of radius `3/2` (exchanging `p` and
`q`), damped to the identity outside radius `2` (so fixing `y`), and `fullTwist` is the rotation
by `2π` about `2` on the disc of radius `3/2` (containing `q`, `y`), damped to the identity
outside radius `2` (so fixing `p`): the Dehn twist about a curve enclosing `q` and `y`.

**Convention.** Carrying a point of the fiber once counterclockwise around `w = 0`, keeping its
block coordinate fixed in each block, returns it moved by `halfTwist`; around `w = 1`, by
`fullTwist`. A counterclockwise loop around `0` leaves `baseA` through the upper half-plane,
where the coordinates agree, and comes back through the lower half-plane, where the `blockA`
coordinate is `halfTwist` of the `blockB` coordinate. A counterclockwise loop around `1` crosses
the slit `[1, ∞)` in the other direction: it leaves `baseA` through the lower half-plane, where
the `blockB` coordinate is `fullTwist` of the `blockA` coordinate, and comes back through the
upper half-plane. This is why the two twists enter `pw` with opposite signs, and it is the sense
in which the monodromy is the positive half-twist over `B` and the positive full twist over `C`.
The relations (2.4)-(2.5) are proved from this convention in `BundleLoops.lean`.

In these coordinates the holes do not move, so the neighbourhoods of the holes over the whole
base and the inner and outer parts of the fiber over the ends of the base are products: these
are the seams of X l.493-512. All transitions are rigid rotations there.

## Main declarations

* `ExoticS4.KnotBar.punctures`, `baseA`, `baseB`, `blockA`, `blockB`.
* `ExoticS4.KnotBar.halfTwist`, `fullTwist`, `pw`.
* `ExoticS4.KnotBar.bundleTransition`: the gluing map as an open partial homeomorphism of `ℂ²`.
* `ExoticS4.KnotBar.BundleSpace`: the glued bundle, with `ChartedSpace (ℂ × ℂ)`,
  `IsManifold 𝓘(ℝ, ℂ × ℂ) ∞` and `T2Space` instances.
* `ExoticS4.KnotBar.BundleSpace.proj`: the projection to the base, with values in `ℂ ∖ {0, 1}`.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- The holes `p = -1`, `q = 1`, `y = 3` of the fiber. -/
def punctures : Set ℂ := {-1, 1, 3}

theorem isClosed_punctures : IsClosed punctures :=
  (((Set.finite_singleton _).insert _).insert _).isClosed

/-- The profile of both twists: `1` up to radius `3/2`, `0` from radius `2`. -/
noncomputable def twistProfile : ℝ → ℝ := profile (3 / 2) 2

theorem twistProfile_lt : ((3 : ℝ) / 2) ^ 2 < 2 ^ 2 := by norm_num

/-- The positive half-twist of `p, q` (X l.469), up to the sign `s = ±1`: the rotation by `s π`
about `0`. -/
noncomputable def halfTwist (s : ℝ) : ℂ → ℂ := twist 0 (s * Real.pi) twistProfile

/-- The positive full twist of `q, y` (X l.470), up to the sign `s = ±1`: the rotation by `2 s π`
about `2`. -/
noncomputable def fullTwist (s : ℝ) : ℂ → ℂ := twist 2 (s * (2 * Real.pi)) twistProfile

theorem exp_sign_pi {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Complex.exp ((s * Real.pi : ℝ) * Complex.I) = -1 := by
  rcases hs with rfl | rfl
  · simp
  · have : ((-1 * Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

theorem exp_sign_two_pi {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Complex.exp ((s * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
  rcases hs with rfl | rfl
  · simp [Complex.exp_two_pi_mul_I]
  · have : ((-1 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- The half-twist exchanges `p` and `q` and fixes `y`. -/
theorem halfTwist_punctures {s : ℝ} (hs : s = 1 ∨ s = -1) :
    halfTwist s (-1) = 1 ∧ halfTwist s 1 = -1 ∧ halfTwist s 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt (by norm_num), exp_sign_pi hs]
    norm_num
  · rw [halfTwist, twistProfile, twist_of_le 0 _ twistProfile_lt (by norm_num), exp_sign_pi hs]
    norm_num
  · rw [halfTwist, twistProfile, twist_of_ge 0 _ twistProfile_lt (by norm_num)]

/-- The full twist fixes the three holes. -/
theorem fullTwist_punctures {s : ℝ} (hs : s = 1 ∨ s = -1) :
    fullTwist s (-1) = -1 ∧ fullTwist s 1 = 1 ∧ fullTwist s 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fullTwist, twistProfile, twist_of_ge 2 _ twistProfile_lt (by norm_num)]
  · rw [fullTwist, twistProfile, twist_of_le 2 _ twistProfile_lt (by norm_num),
      exp_sign_two_pi hs]
    norm_num
  · rw [fullTwist, twistProfile, twist_of_le 2 _ twistProfile_lt (by norm_num),
      exp_sign_two_pi hs]
    norm_num

/-- The transition map of the bundle over the base point `w`, with sign `s`: the identity over
the upper half-plane, the half-twist over the lower left quadrant and the inverse full twist
over the lower right quadrant. The signs are opposite because a counterclockwise loop around `0`
crosses the slit `(-∞, 0]` downwards and one around `1` crosses the slit `[1, ∞)` upwards. -/
noncomputable def pw (s : ℝ) (w f : ℂ) : ℂ :=
  if 0 < w.im then f else if w.re < 1 / 2 then halfTwist s f else fullTwist (-s) f

theorem pw_neg_pw (s : ℝ) (w f : ℂ) : pw (-s) w (pw s w f) = f := by
  unfold pw
  split_ifs
  · rfl
  · simpa [halfTwist, neg_mul] using twist_neg_twist 0 (s * Real.pi) twistProfile f
  · simpa [fullTwist, neg_mul] using twist_twist_neg 2 (s * (2 * Real.pi)) twistProfile f

theorem pw_mem_punctures {s : ℝ} (hs : s = 1 ∨ s = -1) (w : ℂ) {f : ℂ} (hf : f ∈ punctures) :
    pw s w f ∈ punctures := by
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact .inr rfl
    · exact .inl (by norm_num)
  obtain ⟨h1, h2, h3⟩ := halfTwist_punctures hs
  obtain ⟨h4, h5, h6⟩ := fullTwist_punctures hs'
  unfold pw
  simp only [punctures, mem_insert_iff, mem_singleton_iff] at hf ⊢
  split_ifs
  · exact hf
  · rcases hf with rfl | rfl | rfl <;> simp [h1, h2, h3]
  · rcases hf with rfl | rfl | rfl <;> simp [h4, h5, h6]

theorem pw_notMem_punctures {s : ℝ} (hs : s = 1 ∨ s = -1) (w : ℂ) {f : ℂ}
    (hf : f ∉ punctures) : pw s w f ∉ punctures := fun h ↦
  hf (by
    have hs' : -s = 1 ∨ -s = -1 := by
      rcases hs with rfl | rfl
      · exact .inr rfl
      · exact .inl (by norm_num)
    simpa [pw_neg_pw] using pw_mem_punctures hs' w h)

/-- The first base chart: the plane cut along `(-∞, 0]` and `[1, ∞)`. -/
def baseA : Set ℂ := {w | w.im ≠ 0 ∨ (0 < w.re ∧ w.re < 1)}

/-- The second base chart: the plane cut along `[0, 1]` and along the line `Re w = 1/2`. -/
def baseB : Set ℂ := {w | w.re ≠ 1 / 2 ∧ (w.im ≠ 0 ∨ w.re < 0 ∨ 1 < w.re)}

theorem isOpen_baseA : IsOpen baseA :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

theorem isOpen_baseB : IsOpen baseB :=
  (isOpen_ne_fun Complex.continuous_re continuous_const).inter
    ((isOpen_ne_fun Complex.continuous_im continuous_const).union
      ((isOpen_lt Complex.continuous_re continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_re)))

/-- The two base charts cover the pair of pants `ℂ ∖ {0, 1}`. -/
theorem baseA_union_baseB : baseA ∪ baseB = {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
  ext w
  simp only [baseA, baseB, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | ⟨-, h⟩) <;> refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩ <;> subst hw <;> norm_num at h
  · rintro ⟨h0, h1⟩
    by_cases him : w.im = 0
    · by_cases hre : 0 < w.re ∧ w.re < 1
      · exact .inl (.inr hre)
      · right
        have h0' : w.re ≠ 0 := fun h ↦ h0 (Complex.ext h him)
        have h1' : w.re ≠ 1 := fun h ↦ h1 (Complex.ext h him)
        rw [not_and_or, not_lt, not_lt] at hre
        rcases hre with h | h
        · exact ⟨by linarith, .inr (.inl (lt_of_le_of_ne h h0'))⟩
        · exact ⟨by linarith, .inr (.inr (lt_of_le_of_ne h (Ne.symm h1')))⟩
    · exact .inl (.inl him)

/-- The two base charts meet in the four open quadrants. -/
theorem mem_baseA_and_baseB {w : ℂ} : w ∈ baseA ∧ w ∈ baseB ↔ w.re ≠ 1 / 2 ∧ w.im ≠ 0 := by
  simp only [baseA, baseB, mem_ofPred_eq]
  constructor
  · rintro ⟨h | ⟨h, h'⟩, hre, h2 | h2 | h2⟩
    · exact ⟨hre, h⟩
    · exact ⟨hre, h⟩
    · exact ⟨hre, h⟩
    · exact ⟨hre, h2⟩
    · linarith
    · linarith
  · rintro ⟨hre, him⟩
    exact ⟨.inl him, hre, .inl him⟩

/-- The first block `fiber × baseA`, an open subset of `ℂ²`. -/
def blockA : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | p.1 ∉ punctures ∧ p.2 ∈ baseA},
    (isClosed_punctures.isOpen_compl.preimage continuous_fst).inter
      (isOpen_baseA.preimage continuous_snd)⟩

/-- The second block `fiber × baseB`, an open subset of `ℂ²`. -/
def blockB : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | p.1 ∉ punctures ∧ p.2 ∈ baseB},
    (isClosed_punctures.isOpen_compl.preimage continuous_fst).inter
      (isOpen_baseB.preimage continuous_snd)⟩

instance : Nonempty blockA :=
  ⟨⟨(0, 1 / 2), by simp [blockA, punctures, baseA]; norm_num⟩⟩

instance : Nonempty blockB :=
  ⟨⟨(0, -1), by simp [blockB, punctures, baseB]; norm_num⟩⟩

/-- The overlap of the two blocks, as a subset of `ℂ²`. -/
def overlapSet : Set (ℂ × ℂ) := {p | p.1 ∉ punctures ∧ p.2.re ≠ 1 / 2 ∧ p.2.im ≠ 0}

theorem isOpen_overlapSet : IsOpen overlapSet :=
  (isClosed_punctures.isOpen_compl.preimage continuous_fst).inter
    ((isOpen_ne_fun (Complex.continuous_re.comp continuous_snd) continuous_const).inter
      (isOpen_ne_fun (Complex.continuous_im.comp continuous_snd) continuous_const))

/-- The fiberwise transition map `(f, w) ↦ (pw s w f, w)` is smooth on the overlap. -/
theorem contDiffOn_pw (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ (pw s p.2 p.1, p.2)) overlapSet := by
  have hH : ContDiff ℝ ∞ (halfTwist s) := contDiff_twist _ _ (contDiff_profile _ _)
  have hF : ContDiff ℝ ∞ (fullTwist (-s)) := contDiff_twist _ _ (contDiff_profile _ _)
  have him : Continuous fun p : ℂ × ℂ ↦ p.2.im := Complex.continuous_im.comp continuous_snd
  have hre : Continuous fun p : ℂ × ℂ ↦ p.2.re := Complex.continuous_re.comp continuous_snd
  rintro p ⟨-, hpre, hpim⟩
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_gt_of_ne hpim with him' | him'
  · rcases lt_or_gt_of_ne hpre with hre' | hre'
    · have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ (halfTwist s p.1, p.2)) p :=
        ((hH.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt him continuous_const).mem_nhds him',
        (isOpen_lt hre continuous_const).mem_nhds hre'] with q hq hq'
      simp only [pw, not_lt.2 hq.le, hq', ↓reduceIte]
    · have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ ↦ (fullTwist (-s) p.1, p.2)) p :=
        ((hF.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt him continuous_const).mem_nhds him',
        (isOpen_lt continuous_const hre).mem_nhds hre'] with q hq hq'
      simp only [pw, not_lt.2 hq.le, not_lt.2 hq'.le, ↓reduceIte]
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const him).mem_nhds him'] with q hq
    simp [pw, hq]

/-- The gluing map of the bundle, as an open partial homeomorphism of `ℂ²`: on the overlap,
`(f, w) ↦ (pw (-1) w f, w)`. -/
noncomputable def bundleTransition : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (pw (-1) p.2 p.1, p.2)
  invFun p := (pw 1 p.2 p.1, p.2)
  source := overlapSet
  target := overlapSet
  map_source' p hp := ⟨pw_notMem_punctures (.inr rfl) _ hp.1, hp.2⟩
  map_target' p hp := ⟨pw_notMem_punctures (.inl rfl) _ hp.1, hp.2⟩
  left_inv' p _ := by
    have := pw_neg_pw (-1) p.2 p.1
    rw [neg_neg] at this
    simp [this]
  right_inv' p _ := by simp [pw_neg_pw 1 p.2 p.1]
  open_source := isOpen_overlapSet
  open_target := isOpen_overlapSet
  continuousOn_toFun := (contDiffOn_pw (-1)).continuousOn
  continuousOn_invFun := (contDiffOn_pw 1).continuousOn

theorem bundleTransition_source_subset : bundleTransition.source ⊆ blockA := fun _ hp ↦
  ⟨hp.1, (mem_baseA_and_baseB.2 hp.2).1⟩

theorem bundleTransition_target_subset : bundleTransition.target ⊆ blockB := fun _ hp ↦
  ⟨hp.1, (mem_baseA_and_baseB.2 hp.2).2⟩

/-- The gluing map between the two blocks. -/
noncomputable def bundleGlue : OpenPartialHomeomorph blockA blockB :=
  Opens.restr bundleTransition blockA blockB bundleTransition_source_subset
    bundleTransition_target_subset

/-- **The bundle of four-holed spheres over the pair of pants** (X l.467-475), interior. -/
def BundleSpace : Type := OpenGlue bundleGlue

namespace BundleSpace

noncomputable instance : TopologicalSpace BundleSpace :=
  inferInstanceAs (TopologicalSpace (OpenGlue bundleGlue))

noncomputable instance : ChartedSpace (ℂ × ℂ) BundleSpace :=
  OpenGlue.chartedSpace bundleGlue

theorem contMDiffOn_bundleGlue :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ bundleGlue bundleGlue.source :=
  Opens.contMDiffOn_restr (contDiffOn_pw (-1))

theorem contMDiffOn_bundleGlue_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ bundleGlue.symm bundleGlue.target :=
  Opens.contMDiffOn_restr_symm (contDiffOn_pw 1)

instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ BundleSpace :=
  OpenGlue.isManifold contMDiffOn_bundleGlue contMDiffOn_bundleGlue_symm

theorem bundleGlue_apply_snd {x : blockA} (hx : x ∈ bundleGlue.source) :
    (bundleGlue x : ℂ × ℂ).2 = (x : ℂ × ℂ).2 := by
  rw [bundleGlue, Opens.restr_apply hx]
  rfl

/-- The bundle is Hausdorff: two points of different blocks over the same base point are glued,
and the gluing is fiberwise. -/
instance : T2Space BundleSpace :=
  OpenGlue.t2Space <|
    OpenGlue.isClosed_graph_of_proj (π₁ := fun x : blockA ↦ (x : ℂ × ℂ).2)
      (π₂ := fun y : blockB ↦ (y : ℂ × ℂ).2) (continuous_snd.comp continuous_subtypeVal)
      (continuous_snd.comp continuous_subtypeVal) (fun _ hx ↦ bundleGlue_apply_snd hx)
      fun x y hxy ↦ ⟨x.property.1,
        mem_baseA_and_baseB.1 ⟨x.property.2, by rw [hxy]; exact y.property.2⟩⟩

/-- The projection of the bundle to the base. -/
noncomputable def proj : BundleSpace → ℂ :=
  OpenGlue.lift (fun x : blockA ↦ (x : ℂ × ℂ).2) (fun y : blockB ↦ (y : ℂ × ℂ).2)
    fun _ hx ↦ bundleGlue_apply_snd hx

theorem continuous_proj : Continuous proj :=
  OpenGlue.continuous_lift _ (continuous_snd.comp continuous_subtypeVal)
    (continuous_snd.comp continuous_subtypeVal)

/-- The base of the bundle is the pair of pants `ℂ ∖ {0, 1}`. -/
theorem range_proj : range proj = {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
  rw [← baseA_union_baseB]
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective p
    · exact .inl x.property.2
    · exact .inr y.property.2
  · rintro (hw | hw)
    · exact ⟨OpenGlue.inl _ ⟨(0, w), by simp [punctures], hw⟩, rfl⟩
    · exact ⟨OpenGlue.inr _ ⟨(0, w), by simp [punctures], hw⟩, rfl⟩

end BundleSpace

end ExoticS4.KnotBar
