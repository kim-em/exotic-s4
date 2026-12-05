/-
The monodromy relations of the bundle of paper X, Section 2.1.
-/
module

public import ExoticS4.Paper.Manifold.Corner
public import ExoticS4.Paper.Manifold.PathSquare

/-!
# Loops in the bundle and its monodromy relations

Paper X (l.467-475) prescribes the monodromy of the bundle of four-holed spheres over the pair
of pants: the positive half-twist `σ₁` of `p, q` over `B` and the positive full twist `σ₂²` of
`q, y` over `C`. The relations (2.4) and the commutators of (2.5) (X l.738-740) are instances of
the two conjugation relations proved here for `BundleSpace`:

* `loopB_conj`: `γ · b ≃ b · (halfTwist 1 ∘ γ)`, that is `b⁻¹ γ b = σ₁(γ)` in path order,
* `loopC_conj`: `γ · x₅ ≃ x₅ · (fullTwist 1 ∘ γ)`, that is `x₅⁻¹ γ x₅ = σ₂²(γ)`,

for every loop `γ` in the fiber `ℂ ∖ {-1, 1, 3}` based at `fiberBase = 3i`, a point fixed by
both twists ("the basepoint near `z` in the stationary part", X l.734). Here `b = loopB` and
`x₅ = loopC` are the loops at the fixed fiber coordinate `fiberBase` whose base coordinates run
once counterclockwise around `0`, respectively `1`, along three straight segments. These are the
relations of the HNN extensions by which the bundle group is built from the free group of the
fiber. They also confirm the handedness of `pw`: both twists appear with the sign `1`.

Both hold more generally for fiber paths between points fixed by the twist, with the base loop
taken at the two endpoints (`loopBAt_conj`, `loopCAt_conj`). In particular a fiber path fixed
pointwise by a twist commutes with the base loops (`loopBAt_comm`, `loopCAt_comm`): this gives
`[b, y] = 1` and `[x₅, p] = 1` for loops outside the rotating discs, and `[x₇, y] = 1` for a loop
`y` inside the rotating disc at `C`, where the full twist is the identity (`fullTwist_of_inner`).

What is not proved here: the identification of `halfTwist 1 ∘ γ` and `fullTwist 1 ∘ γ` with words
in the Artin generators, which is a computation in the fundamental group of the fiber.

## Main declarations

* `ExoticS4.KnotBar.ptA`, `ptB`: the two blocks as functions `ℂ² → BundleSpace`, continuous on
  `blockA`, `blockB`, with `ptA_eq_ptB` on the overlap.
* `ExoticS4.KnotBar.fiberBase`, `bundleBase`, `fiberLoop`, `loopB`, `loopC`.
* `ExoticS4.KnotBar.loopBAt_conj`, `loopCAt_conj`, `loopB_conj`, `loopC_conj`, `loopBAt_comm`,
  `loopCAt_comm`.
* `ExoticS4.KnotBar.fibA_homotopic_of_starConvex`: the tool for homotopies inside the fiber.
-/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

/-! ### The blocks as partial sections -/

open Classical in
/-- The first block as a function on `ℂ²`, with a junk value outside `blockA`. -/
noncomputable def ptA (p : ℂ × ℂ) : BundleSpace :=
  if h : p ∈ blockA then OpenGlue.inl bundleGlue ⟨p, h⟩
  else OpenGlue.inl bundleGlue (Classical.arbitrary blockA)

open Classical in
/-- The second block as a function on `ℂ²`, with a junk value outside `blockB`. -/
noncomputable def ptB (p : ℂ × ℂ) : BundleSpace :=
  if h : p ∈ blockB then OpenGlue.inr bundleGlue ⟨p, h⟩
  else OpenGlue.inr bundleGlue (Classical.arbitrary blockB)

theorem ptA_of_mem {p : ℂ × ℂ} (h : p ∈ blockA) : ptA p = OpenGlue.inl bundleGlue ⟨p, h⟩ := by
  simp only [ptA, h, ↓reduceDIte]
  rfl

theorem ptB_of_mem {p : ℂ × ℂ} (h : p ∈ blockB) : ptB p = OpenGlue.inr bundleGlue ⟨p, h⟩ := by
  simp only [ptB, h, ↓reduceDIte]
  rfl

theorem continuousOn_ptA : ContinuousOn ptA blockA := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (blockA : Set (ℂ × ℂ)).domRestrict ptA = OpenGlue.inl bundleGlue := by
    funext x
    exact ptA_of_mem x.property
  rw [this]
  exact OpenGlue.continuous_inl

theorem continuousOn_ptB : ContinuousOn ptB blockB := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (blockB : Set (ℂ × ℂ)).domRestrict ptB = OpenGlue.inr bundleGlue := by
    funext x
    exact ptB_of_mem x.property
  rw [this]
  exact OpenGlue.continuous_inr

/-- The change of coordinates between the blocks. -/
theorem ptA_eq_ptB {p : ℂ × ℂ} (h : p ∈ overlapSet) : ptA p = ptB (pw (-1) p.2 p.1, p.2) := by
  have hA : p ∈ blockA := bundleTransition_source_subset h
  have hB : bundleTransition p ∈ blockB :=
    bundleTransition_target_subset (bundleTransition.map_source h)
  have hs : (⟨p, hA⟩ : blockA) ∈ bundleGlue.source := h
  rw [ptA_of_mem hA, show (pw (-1) p.2 p.1, p.2) = bundleTransition p from rfl, ptB_of_mem hB]
  exact OpenGlue.inl_eq_inr_iff.2 ⟨hs, Subtype.ext (bundleGlue_apply hs)⟩

theorem pw_of_im_pos (s : ℝ) {w : ℂ} (h : 0 < w.im) (f : ℂ) : pw s w f = f := by
  simp [pw, h]

theorem pw_of_lowerLeft (s : ℝ) {w : ℂ} (h : w.im < 0) (h' : w.re < 1 / 2) (f : ℂ) :
    pw s w f = halfTwist s f := by
  simp only [pw, not_lt.2 h.le, h', ↓reduceIte]

theorem pw_of_lowerRight (s : ℝ) {w : ℂ} (h : w.im < 0) (h' : 1 / 2 < w.re) (f : ℂ) :
    pw s w f = fullTwist (-s) f := by
  simp only [pw, not_lt.2 h.le, not_lt.2 h'.le, ↓reduceIte]

/-! ### Base points -/

/-- The base point of the fiber: a point fixed by both twists. It lies above the holes, so that
the Artin loops with straight tails to `p, q, y` have product `p q y` (in path order) enclosing
the three holes counterclockwise, as in X l.734-735; with this choice `σ₁(q) = p` and
`σ₁(p) = p q p⁻¹`, the form of (2.4). -/
noncomputable def fiberBase : ℂ := ⟨0, 3⟩

/-- Corners of the base loops: upper left, lower left, the point `1/4` of the interval `(0, 1)`,
lower right and upper right. -/
noncomputable def wUL : ℂ := ⟨-1 / 4, 1 / 4⟩

@[inherit_doc wUL] noncomputable def wLL : ℂ := ⟨-1 / 4, -1 / 4⟩

@[inherit_doc wUL] noncomputable def wMid : ℂ := ⟨1 / 4, 0⟩

@[inherit_doc wUL] noncomputable def wLR : ℂ := ⟨5 / 4, -1 / 4⟩

@[inherit_doc wUL] noncomputable def wUR : ℂ := ⟨5 / 4, 1 / 4⟩

theorem fiberBase_notMem : fiberBase ∉ punctures := by
  simp [fiberBase, punctures, Complex.ext_iff]

theorem halfTwist_fiberBase (s : ℝ) : halfTwist s fiberBase = fiberBase := by
  rw [halfTwist, twistProfile, twist_of_ge 0 _ twistProfile_lt]
  simp only [fiberBase, sub_zero, Complex.normSq_mk]
  norm_num

theorem fullTwist_fiberBase (s : ℝ) : fullTwist s fiberBase = fiberBase := by
  rw [fullTwist, twistProfile, twist_of_ge 2 _ twistProfile_lt]
  simp only [fiberBase, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
    Complex.im_ofNat]
  norm_num

theorem pw_fiberBase (s : ℝ) (w : ℂ) : pw s w fiberBase = fiberBase := by
  unfold pw
  split_ifs
  · rfl
  · exact halfTwist_fiberBase s
  · exact fullTwist_fiberBase _

theorem halfTwist_notMem {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℂ} (hf : f ∉ punctures) :
    halfTwist s f ∉ punctures := by
  have := pw_notMem_punctures hs wLL hf
  rwa [pw_of_lowerLeft s (by norm_num [wLL]) (by norm_num [wLL])] at this

theorem fullTwist_notMem {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℂ} (hf : f ∉ punctures) :
    fullTwist s f ∉ punctures := by
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact .inr rfl
    · exact .inl (by norm_num)
  have := pw_notMem_punctures hs' wLR hf
  rwa [pw_of_lowerRight (-s) (by norm_num [wLR]) (by norm_num [wLR]), neg_neg] at this

theorem continuous_halfTwist (s : ℝ) : Continuous (halfTwist s) :=
  (contDiff_twist _ _ (contDiff_profile _ _)).continuous

theorem continuous_fullTwist (s : ℝ) : Continuous (fullTwist s) :=
  (contDiff_twist _ _ (contDiff_profile _ _)).continuous

/-! ### Segments in the base -/

theorem segment_re (a b : ℂ) (t : I) :
    (Path.segment a b t).re = a.re + t * (b.re - a.re) := by
  simp [AffineMap.lineMap_apply]
  ring

theorem segment_im (a b : ℂ) (t : I) :
    (Path.segment a b t).im = a.im + t * (b.im - a.im) := by
  simp [AffineMap.lineMap_apply]
  ring

theorem segB₁_mem (t : I) : Path.segment wUL wLL t ∈ baseB := by
  refine ⟨?_, .inr (.inl ?_)⟩ <;> rw [segment_re] <;> norm_num [wUL, wLL]

theorem segB₂_mem (t : I) : Path.segment wLL wMid t ∈ baseA := by
  by_cases h : (Path.segment wLL wMid t).im = 0
  · have ht : (t : ℝ) = 1 := by
      rw [segment_im] at h
      norm_num [wLL, wMid] at h
      linarith
    refine .inr ⟨?_, ?_⟩ <;> rw [segment_re, ht] <;> norm_num [wLL, wMid]
  · exact .inl h

theorem segB₃_mem (t : I) : Path.segment wMid wUL t ∈ baseA := by
  by_cases h : (Path.segment wMid wUL t).im = 0
  · have ht : (t : ℝ) = 0 := by
      rw [segment_im] at h
      norm_num [wUL, wMid] at h
      simp [h]
    refine .inr ⟨?_, ?_⟩ <;> rw [segment_re, ht] <;> norm_num [wUL, wMid]
  · exact .inl h

theorem segC₁_mem (t : I) : Path.segment wUL wLR t ∈ baseA := by
  by_cases h : (Path.segment wUL wLR t).im = 0
  · have ht : (t : ℝ) = 1 / 2 := by
      rw [segment_im] at h
      norm_num [wUL, wLR] at h
      linarith
    refine .inr ⟨?_, ?_⟩ <;> rw [segment_re, ht] <;> norm_num [wUL, wLR]
  · exact .inl h

theorem segC₂_mem (t : I) : Path.segment wLR wUR t ∈ baseB := by
  refine ⟨?_, .inr (.inr ?_)⟩ <;> rw [segment_re] <;> norm_num [wUR, wLR]

theorem segC₃_mem (t : I) : Path.segment wUR wUL t ∈ baseA := by
  refine .inl ?_
  rw [segment_im]
  norm_num [wUL, wUR]

/-! ### Paths in the bundle -/

/-- A fiber path over the base point `w`, in the coordinates of the first block. -/
noncomputable def fibA {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures) {w : ℂ}
    (hw : w ∈ baseA) : Path (ptA (f, w)) (ptA (f', w)) :=
  pathOn (γ.prod (Path.refl w)) continuousOn_ptA fun s ↦ ⟨hγ s, hw⟩

/-- A base path in `baseA` at the fiber coordinate `f`. -/
noncomputable def basA {f : ℂ} (hf : f ∉ punctures) {w w' : ℂ} (β : Path w w')
    (hβ : ∀ t, β t ∈ baseA) : Path (ptA (f, w)) (ptA (f, w')) :=
  pathOn ((Path.refl f).prod β) continuousOn_ptA fun t ↦ ⟨hf, hβ t⟩

theorem ptA_eq_ptB_of_fixed {f w : ℂ} (hf : f ∉ punctures) (hw : w.re ≠ 1 / 2 ∧ w.im ≠ 0)
    (h : pw (-1) w f = f) : ptA (f, w) = ptB (f, w) := by
  rw [ptA_eq_ptB ⟨hf, hw⟩, h]

/-- A base path in `baseB` at a fiber coordinate `f` fixed by the transitions at both ends,
with endpoints written in the coordinates of the first block. -/
noncomputable def basB {f : ℂ} (hf : f ∉ punctures) {w w' : ℂ} (β : Path w w')
    (hβ : ∀ t, β t ∈ baseB) (hw : w.re ≠ 1 / 2 ∧ w.im ≠ 0) (hw' : w'.re ≠ 1 / 2 ∧ w'.im ≠ 0)
    (h : pw (-1) w f = f) (h' : pw (-1) w' f = f) : Path (ptA (f, w)) (ptA (f, w')) :=
  (pathOn ((Path.refl f).prod β) continuousOn_ptB fun t ↦ ⟨hf, hβ t⟩).cast
    (ptA_eq_ptB_of_fixed hf hw h) (ptA_eq_ptB_of_fixed hf hw' h')

/-- A fiber path commutes with a base path inside the first block. -/
theorem square_A {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures) (hf : f ∉ punctures)
    (hf' : f' ∉ punctures) {w w' : ℂ} (β : Path w w') (hβ : ∀ t, β t ∈ baseA) :
    ((fibA γ hγ (by simpa using hβ 0)).trans (basA hf' β hβ)).Homotopic
      ((basA hf β hβ).trans (fibA γ hγ (by simpa using hβ 1))) := by
  have hc : Continuous fun x : I × I ↦ ptA (γ x.1, β x.2) :=
    continuousOn_ptA.comp_continuous (by fun_prop) fun x ↦ ⟨hγ x.1, hβ x.2⟩
  refine homotopic_of_square ⟨_, hc⟩ _ _ _ _ ?_ ?_ ?_ ?_ <;> intro t
  · change ptA (γ t, w) = ptA (γ t, β 0)
    rw [β.source]
  · change ptA (f', β t) = ptA (γ 1, β t)
    rw [γ.target]
  · change ptA (f, β t) = ptA (γ 0, β t)
    rw [γ.source]
  · change ptA (γ t, w') = ptA (γ t, β 1)
    rw [β.target]

/-- A fiber path crossing the second block: if the paths `γ` at `w` and `γ'` at `w'`, written
in the coordinates of the first block, are the same path `δ` in the coordinates of the second,
then `γ · β ≃ β · γ'`. -/
theorem square_B {f f' : ℂ} (γ γ' δ : Path f f') (hγ : ∀ s, γ s ∉ punctures)
    (hγ' : ∀ s, γ' s ∉ punctures) (hδ : ∀ s, δ s ∉ punctures) (hf : f ∉ punctures)
    (hf' : f' ∉ punctures) {w w' : ℂ} (β : Path w w')
    (hβ : ∀ t, β t ∈ baseB) (hw : w.re ≠ 1 / 2 ∧ w.im ≠ 0) (hw' : w'.re ≠ 1 / 2 ∧ w'.im ≠ 0)
    (hwA : w ∈ baseA) (hwA' : w' ∈ baseA) (h : ∀ s, pw (-1) w (γ s) = δ s)
    (h' : ∀ s, pw (-1) w' (γ' s) = δ s) (e₀ : pw (-1) w f = f) (e₀' : pw (-1) w' f = f)
    (e₁ : pw (-1) w f' = f') (e₁' : pw (-1) w' f' = f') :
    ((fibA γ hγ hwA).trans (basB hf' β hβ hw hw' e₁ e₁')).Homotopic
      ((basB hf β hβ hw hw' e₀ e₀').trans (fibA γ' hγ' hwA')) := by
  have hc : Continuous fun x : I × I ↦ ptB (δ x.1, β x.2) :=
    continuousOn_ptB.comp_continuous (by fun_prop) fun x ↦ ⟨hδ x.1, hβ x.2⟩
  refine homotopic_of_square ⟨_, hc⟩ _ _ _ _ ?_ ?_ ?_ ?_ <;> intro t
  · change ptA (γ t, w) = ptB (δ t, β 0)
    rw [β.source, ptA_eq_ptB (p := (γ t, w)) ⟨hγ t, hw⟩, h]
  · change ptB (f', β t) = ptB (δ 1, β t)
    rw [δ.target]
  · change ptB (f, β t) = ptB (δ 0, β t)
    rw [δ.source]
  · change ptA (γ' t, w') = ptB (δ t, β 1)
    rw [β.target, ptA_eq_ptB (p := (γ' t, w')) ⟨hγ' t, hw'⟩, h']

/-- Fiber paths with the same endpoints inside a star-convex set that misses the holes are
homotopic in the bundle. -/
theorem fibA_homotopic_of_starConvex {S : Set ℂ} {c : ℂ} (hS : StarConvex ℝ c S)
    (hSp : ∀ f ∈ S, f ∉ punctures) {f f' : ℂ} (γ γ' : Path f f') (h : ∀ s, γ s ∈ S)
    (h' : ∀ s, γ' s ∈ S) {w : ℂ} (hw : w ∈ baseA) :
    (fibA γ (fun s ↦ hSp _ (h s)) hw).Homotopic (fibA γ' (fun s ↦ hSp _ (h' s)) hw) := by
  have hj : ContinuousOn (fun f : ℂ ↦ ptA (f, w)) S :=
    continuousOn_ptA.comp (by fun_prop) fun f hf ↦ ⟨hSp f hf, hw⟩
  exact pathOn_homotopic_of_starConvex hS hj γ γ' h h'

/-! ### The loops and their conjugation relations -/

/-- The base point of the bundle. -/
noncomputable def bundleBase : BundleSpace := ptA (fiberBase, wUL)

theorem wUL_mem : wUL ∈ baseA := .inl (by norm_num [wUL])

/-- A loop in the fiber over the base point. -/
noncomputable def fiberLoop (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) :
    Path bundleBase bundleBase :=
  fibA γ hγ wUL_mem

/-- The image of a fiber path under a map fixing its endpoints. -/
noncomputable def mapPath {T : ℂ → ℂ} (hT : Continuous T) {f f' : ℂ} (hf : T f = f)
    (hf' : T f' = f') (γ : Path f f') : Path f f' :=
  (γ.map hT).cast hf.symm hf'.symm

@[simp]
theorem mapPath_apply {T : ℂ → ℂ} (hT : Continuous T) {f f' : ℂ} (hf : T f = f)
    (hf' : T f' = f') (γ : Path f f') (s : I) : mapPath hT hf hf' γ s = T (γ s) := rfl

theorem halfTwist_neg_of_fixed {f : ℂ} (h : halfTwist 1 f = f) : halfTwist (-1) f = f := by
  have := twist_neg_twist 0 (1 * Real.pi) twistProfile f
  rw [← neg_mul] at this
  calc halfTwist (-1) f = halfTwist (-1) (halfTwist 1 f) := by rw [h]
    _ = f := this

/-- The loop over `wUL` at the fiber coordinate `f` whose base coordinate runs once
counterclockwise around the end `B` (`w = 0`), for `f` fixed by the half-twist. -/
noncomputable def loopBAt {f : ℂ} (hf : f ∉ punctures) (h : halfTwist 1 f = f) :
    Path (ptA (f, wUL)) (ptA (f, wUL)) :=
  ((basB hf (Path.segment wUL wLL) segB₁_mem (by norm_num [wUL]) (by norm_num [wLL])
      (pw_of_im_pos _ (by norm_num [wUL]) _)
      ((pw_of_lowerLeft _ (by norm_num [wLL]) (by norm_num [wLL]) _).trans
        (halfTwist_neg_of_fixed h))).trans
    (basA hf (Path.segment wLL wMid) segB₂_mem)).trans (basA hf (Path.segment wMid wUL) segB₃_mem)

/-- The loop over `wUL` at the fiber coordinate `f` whose base coordinate runs once
counterclockwise around the end `C` (`w = 1`), for `f` fixed by the full twist. -/
noncomputable def loopCAt {f : ℂ} (hf : f ∉ punctures) (h : fullTwist 1 f = f) :
    Path (ptA (f, wUL)) (ptA (f, wUL)) :=
  ((basA hf (Path.segment wUL wLR) segC₁_mem).trans
    (basB hf (Path.segment wLR wUR) segC₂_mem (by norm_num [wLR]) (by norm_num [wUR])
      ((pw_of_lowerRight _ (by norm_num [wLR]) (by norm_num [wLR]) _).trans (by rwa [neg_neg]))
      (pw_of_im_pos _ (by norm_num [wUR]) _))).trans
    (basA hf (Path.segment wUR wUL) segC₃_mem)

/-- The loop `b = x₄` of X l.733: the base coordinate runs once counterclockwise around the end
`B`, at the fiber coordinate `fiberBase`. -/
noncomputable def loopB : Path bundleBase bundleBase :=
  loopBAt fiberBase_notMem (halfTwist_fiberBase 1)

/-- The loop `x₅` of X l.740: the base coordinate runs once counterclockwise around the end `C`,
at the fiber coordinate `fiberBase`. -/
noncomputable def loopC : Path bundleBase bundleBase :=
  loopCAt fiberBase_notMem (fullTwist_fiberBase 1)

/-- **Monodromy over `B`**, for fiber paths between points fixed by the half-twist:
`γ · b_{f'} ≃ b_f · σ₁(γ)`. -/
theorem loopBAt_conj {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures)
    (hf : f ∉ punctures) (hf' : f' ∉ punctures) (h : halfTwist 1 f = f)
    (h' : halfTwist 1 f' = f') :
    ((fibA γ hγ wUL_mem).trans (loopBAt hf' h')).Homotopic
      ((loopBAt hf h).trans (fibA (mapPath (continuous_halfTwist 1) h h' γ)
        (fun s ↦ halfTwist_notMem (.inl rfl) (hγ s)) wUL_mem)) := by
  have hγ' : ∀ s, mapPath (continuous_halfTwist 1) h h' γ s ∉ punctures :=
    fun s ↦ halfTwist_notMem (.inl rfl) (hγ s)
  refine conj_of_three_squares
    (square_B γ _ γ hγ hγ' hγ hf hf' _ segB₁_mem (by norm_num [wUL]) (by norm_num [wLL]) wUL_mem
      (.inl (by norm_num [wLL])) (fun s ↦ pw_of_im_pos _ (by norm_num [wUL]) _) (fun s ↦ ?_)
      _ _ _ _)
    (square_A _ hγ' hf hf' _ segB₂_mem) (square_A _ hγ' hf hf' _ segB₃_mem)
  rw [pw_of_lowerLeft _ (by norm_num [wLL]) (by norm_num [wLL]), mapPath_apply, halfTwist,
    halfTwist]
  simpa using twist_neg_twist 0 (1 * Real.pi) twistProfile (γ s)

/-- **Monodromy over `C`**, for fiber paths between points fixed by the full twist:
`γ · x₅_{f'} ≃ x₅_f · σ₂²(γ)`. -/
theorem loopCAt_conj {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures)
    (hf : f ∉ punctures) (hf' : f' ∉ punctures) (h : fullTwist 1 f = f)
    (h' : fullTwist 1 f' = f') :
    ((fibA γ hγ wUL_mem).trans (loopCAt hf' h')).Homotopic
      ((loopCAt hf h).trans (fibA (mapPath (continuous_fullTwist 1) h h' γ)
        (fun s ↦ fullTwist_notMem (.inl rfl) (hγ s)) wUL_mem)) := by
  have hγ' : ∀ s, mapPath (continuous_fullTwist 1) h h' γ s ∉ punctures :=
    fun s ↦ fullTwist_notMem (.inl rfl) (hγ s)
  refine conj_of_three_squares (square_A _ hγ hf hf' _ segC₁_mem)
    (square_B γ _ (mapPath (continuous_fullTwist 1) h h' γ) hγ hγ' hγ' hf hf' _
      segC₂_mem (by norm_num [wLR]) (by norm_num [wUR]) (.inl (by norm_num [wLR]))
      (.inl (by norm_num [wUR])) (fun s ↦ ?_) (fun s ↦ pw_of_im_pos _ (by norm_num [wUR]) _)
      _ _ _ _)
    (square_A _ hγ' hf hf' _ segC₃_mem)
  rw [pw_of_lowerRight _ (by norm_num [wLR]) (by norm_num [wLR]), mapPath_apply, neg_neg]

/-- **Monodromy over `B`.** `γ · b ≃ b · σ₁(γ)` for every fiber loop `γ`: conjugation by the
base loop around `B` is the positive half-twist. -/
theorem loopB_conj (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) :
    ((fiberLoop γ hγ).trans loopB).Homotopic
      (loopB.trans (fiberLoop
        (mapPath (continuous_halfTwist 1) (halfTwist_fiberBase 1) (halfTwist_fiberBase 1) γ)
        fun s ↦ halfTwist_notMem (.inl rfl) (hγ s))) :=
  loopBAt_conj γ hγ _ _ _ _

/-- **Monodromy over `C`.** `γ · x₅ ≃ x₅ · σ₂²(γ)` for every fiber loop `γ`: conjugation by the
base loop around `C` is the positive full twist. -/
theorem loopC_conj (γ : Path fiberBase fiberBase) (hγ : ∀ s, γ s ∉ punctures) :
    ((fiberLoop γ hγ).trans loopC).Homotopic
      (loopC.trans (fiberLoop
        (mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) (fullTwist_fiberBase 1) γ)
        fun s ↦ fullTwist_notMem (.inl rfl) (hγ s))) :=
  loopCAt_conj γ hγ _ _ _ _

/-- A fiber path fixed pointwise by the half-twist commutes with the loops around `B`. With the
loop `y`, which stays outside the disc of radius `2` about `0`, this is `[b, y] = 1` of (2.4). -/
theorem loopBAt_comm {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures)
    (h : ∀ s, halfTwist 1 (γ s) = γ s) :
    ((fibA γ hγ wUL_mem).trans
        (loopBAt (by simpa using hγ 1) (by simpa using h 1))).Homotopic
      ((loopBAt (by simpa using hγ 0) (by simpa using h 0)).trans (fibA γ hγ wUL_mem)) := by
  have e : mapPath (continuous_halfTwist 1) (by simpa using h 0) (by simpa using h 1) γ = γ := by
    ext s
    exact h s
  have := loopBAt_conj γ hγ (by simpa using hγ 0) (by simpa using hγ 1) (by simpa using h 0)
    (by simpa using h 1)
  simpa only [e] using this

/-- A fiber path fixed pointwise by the full twist commutes with the loops around `C`. With the
loop `p`, which stays outside the disc of radius `2` about `2`, this is `[x₅, p] = 1` of (2.5);
with the loop `y` taken inside the rotating disc, on which the full twist is the identity, it is
`[x₇, y] = 1`. -/
theorem loopCAt_comm {f f' : ℂ} (γ : Path f f') (hγ : ∀ s, γ s ∉ punctures)
    (h : ∀ s, fullTwist 1 (γ s) = γ s) :
    ((fibA γ hγ wUL_mem).trans
        (loopCAt (by simpa using hγ 1) (by simpa using h 1))).Homotopic
      ((loopCAt (by simpa using hγ 0) (by simpa using h 0)).trans (fibA γ hγ wUL_mem)) := by
  have e : mapPath (continuous_fullTwist 1) (by simpa using h 0) (by simpa using h 1) γ = γ := by
    ext s
    exact h s
  have := loopCAt_conj γ hγ (by simpa using hγ 0) (by simpa using hγ 1) (by simpa using h 0)
    (by simpa using h 1)
  simpa only [e] using this

/-- The full twist is the identity on the rotating disc `|f - 2| ≤ 3/2`. -/
theorem fullTwist_of_inner (s : ℝ) (hs : s = 1 ∨ s = -1) {f : ℂ}
    (hf : Complex.normSq (f - 2) ≤ (3 / 2 : ℝ) ^ 2) : fullTwist s f = f := by
  rw [fullTwist, twistProfile, twist_of_le 2 _ twistProfile_lt hf, exp_sign_two_pi hs]
  ring

/-- The half-twist is the identity outside the disc `|f| < 2`. -/
theorem halfTwist_of_outer (s : ℝ) {f : ℂ} (hf : (2 : ℝ) ^ 2 ≤ Complex.normSq (f - 0)) :
    halfTwist s f = f := by
  rw [halfTwist, twistProfile, twist_of_ge 0 _ twistProfile_lt hf]

/-- The full twist is the identity outside the disc `|f - 2| < 2`. -/
theorem fullTwist_of_outer (s : ℝ) {f : ℂ} (hf : (2 : ℝ) ^ 2 ≤ Complex.normSq (f - 2)) :
    fullTwist s f = f := by
  rw [fullTwist, twistProfile, twist_of_ge 2 _ twistProfile_lt hf]

end ExoticS4.KnotBar
