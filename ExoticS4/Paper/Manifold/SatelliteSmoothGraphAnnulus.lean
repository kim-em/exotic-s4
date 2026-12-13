import ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

/-!
# Smooth interpolation between two depth graphs

On the angle lift of a collar cylinder, interpolate the two angular
parametrizations at fixed depth fraction. A second coordinate change takes
that fraction to the interval between the two prescribed depth graphs.
-/

open Function Set Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := 𝓘(ℝ, ℝ × ℝ)
private abbrev Cylinder := (𝓡 1).prod 𝓘(ℝ)

/-- Interpolate the chosen real lifts of the two boundary phases.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def graphAnnulusAngle (f₀ f₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - q.2) * f₀ q.1 + q.2 * f₁ q.1

/-- The real lift of the annulus interpolation with prescribed endpoint phases.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def graphAnnulusLift (A B f₀ f₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let x := graphAnnulusAngle f₀ f₁ q
  (x, A x + q.2 * (B x - A x))

private theorem graphAnnulusAngle_smooth {f₀ f₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (graphAnnulusAngle f₀ f₁) :=
  ((contDiff_const.sub contDiff_snd).mul (h₀.comp contDiff_fst)).add
    (contDiff_snd.mul (h₁.comp contDiff_fst))

private theorem graphAnnulusAngle_deriv_pos {f₀ f₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < deriv (fun z ↦ graphAnnulusAngle f₀ f₁ (z, t)) x := by
  have ha := ((h₀.differentiable (by simp) x).hasDerivAt.const_mul (1 - t)).add
    ((h₁.differentiable (by simp) x).hasDerivAt.const_mul t)
  change HasDerivAt (fun z ↦ graphAnnulusAngle f₀ f₁ (z, t)) _ x at ha
  rw [ha.deriv]
  by_cases he : t = 0
  · simpa [he] using hd₀ x
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hd₀ x).le)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm he)) (hd₁ x))

/-- Given two smooth strictly ordered depth graphs, convert depth fraction to
physical depth by a diffeomorphism of the whole plane.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def graphAnnulusDepth (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAB : ∀ x, A x < B x) : (ℝ × ℝ) ≃ₘ⟮Plane, Plane⟯ (ℝ × ℝ) where
  toFun q := (q.1, A q.1 + q.2 * (B q.1 - A q.1))
  invFun q := (q.1, (q.2 - A q.1) / (B q.1 - A q.1))
  left_inv q := Prod.ext rfl (by
    dsimp
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hAB _).ne')])
  right_inv q := Prod.ext rfl (by
    dsimp
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hAB _).ne'), add_sub_cancel])
  contMDiff_toFun := (contDiff_fst.prodMk
    ((hA.comp contDiff_fst).add
      (contDiff_snd.mul ((hB.sub hA).comp contDiff_fst)))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk
    ((contDiff_snd.sub (hA.comp contDiff_fst)).div ((hB.sub hA).comp contDiff_fst)
      (fun q ↦ sub_ne_zero.mpr (hAB q.1).ne'))).contMDiff

/-- Given smooth ordered depth graphs and smooth angular lifts with positive
derivatives, the interpolation is a smooth local diffeomorphism at every
point of the closed band, including both boundary curves.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusLift_local {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLocalDiffeomorphAt Plane Plane ∞ (graphAnnulusLift A B f₀ f₁) (x, t) := by
  let G := graphAnnulusDepth A B hA hB hAB
  let angle (q : ℝ × ℝ) := (graphAnnulusAngle f₀ f₁ q, q.2)
  have ha : IsLocalDiffeomorphAt Plane Plane ∞ angle (x, t) :=
    triangular_local isOpen_univ (graphAnnulusAngle_smooth h₀ h₁).contDiffOn
      contDiff_id.contDiffOn x t (mem_univ t)
      (graphAnnulusAngle_deriv_pos h₀ h₁ hd₀ hd₁ x ht) (by simp)
  exact ha.comp (hg := G.isLocalDiffeomorph (angle (x, t)))

/-- Given two depth graphs and two boundary phases, the lifted interpolation
realizes the specified endpoint phases exactly.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusLift_endpoints (A B f₀ f₁ : ℝ → ℝ) (x : ℝ) :
    graphAnnulusLift A B f₀ f₁ (x, 0) = (f₀ x, A (f₀ x)) ∧
      graphAnnulusLift A B f₀ f₁ (x, 1) = (f₁ x, B (f₁ x)) := by
  constructor <;> simp [graphAnnulusLift, graphAnnulusAngle]

private theorem graphAnnulusAngle_deck {f₀ f₁ : ℝ → ℝ}
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (x t : ℝ) : graphAnnulusAngle f₀ f₁ (x + 1, t) = graphAnnulusAngle f₀ f₁ (x, t) + 1 := by
  simp only [graphAnnulusAngle, hf₀, hf₁]
  ring

private theorem surjective_of_continuous_deck {f : ℝ → ℝ}
    (hc : Continuous f) (hf : ∀ x, f (x + 1) = f x + 1) :
    Surjective f := by
  have hp : Periodic (fun x : ℝ ↦ f x - x) 1 := by
    intro x
    change f (x + 1) - (x + 1) = f x - x
    rw [hf]
    ring
  have hz (n : ℤ) : f (n : ℝ) = f 0 + (n : ℝ) := by
    have h := (hp.int_mul n) 0
    change f (0 + (n : ℝ) * 1) - (0 + (n : ℝ) * 1) = f 0 - 0 at h
    simp only [mul_one, zero_add, sub_zero] at h
    linarith
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt |y - f 0|
  have hpos : f (n : ℝ) = f 0 + n := by exact_mod_cast hz (n : ℤ)
  have hneg : f (-(n : ℝ)) = f 0 - n := by
    simpa [sub_eq_add_neg] using hz (-(n : ℤ))
  have hy : y ∈ Icc (f (-(n : ℝ))) (f (n : ℝ)) := by
    rw [hneg, hpos]
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, _, hxy⟩ := intermediate_value_Icc
    (neg_le_self (Nat.cast_nonneg n : (0 : ℝ) ≤ n)) hc.continuousOn hy
  exact ⟨x, hxy⟩

/-- Given smooth unit-equivariant angular lifts with positive derivatives,
each depth fraction in the unit interval gives an increasing bijection
of the real angle line.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusAngle_bijective {f₀ f₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bijective (fun x ↦ graphAnnulusAngle f₀ f₁ (x, t)) := by
  refine ⟨?_, surjective_of_continuous_deck ?_ (fun x ↦ graphAnnulusAngle_deck hf₀ hf₁ x t)⟩
  · exact (strictMono_of_deriv_pos
      (fun x ↦ graphAnnulusAngle_deriv_pos h₀ h₁ hd₀ hd₁ x ht)).injective
  · exact (graphAnnulusAngle_smooth h₀ h₁).continuous.comp
      (continuous_id.prodMk continuous_const)

/-- Given smooth ordered depth graphs and positive smooth unit-equivariant
angular lifts, the interpolation maps the lifted closed band bijectively
onto the closed region between the graphs.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusLift_bijOn {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1) :
    BijOn (graphAnnulusLift A B f₀ f₁) (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
      {q | q.2 ∈ Icc (A q.1) (B q.1)} := by
  let G := graphAnnulusDepth A B hA hB hAB
  let angle (q : ℝ × ℝ) := (graphAnnulusAngle f₀ f₁ q, q.2)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    let x := graphAnnulusAngle f₀ f₁ q
    change A x + q.2 * (B x - A x) ∈ Icc (A x) (B x)
    refine ⟨le_add_of_nonneg_right (mul_nonneg hq.1 (sub_nonneg.mpr (hAB x).le)), ?_⟩
    have h := mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr (hAB x).le)
    linarith
  · intro q hq r _ he
    have ha := G.injective (show G (angle q) = G (angle r) from he)
    have ht := congrArg Prod.snd ha
    change q.2 = r.2 at ht
    obtain ⟨x, t⟩ := q
    obtain ⟨y, s⟩ := r
    change t = s at ht
    subst s
    exact Prod.ext
      ((graphAnnulusAngle_bijective h₀ h₁ hd₀ hd₁ hf₀ hf₁ hq).injective (congrArg Prod.fst ha))
      rfl
  · intro y hy
    change y.2 ∈ Icc (A y.1) (B y.1) at hy
    let t := (y.2 - A y.1) / (B y.1 - A y.1)
    have hpos := sub_pos.mpr (hAB y.1)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hy.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hy.2 _)⟩
    obtain ⟨x, hx⟩ := (graphAnnulusAngle_bijective h₀ h₁ hd₀ hd₁ hf₀ hf₁ ht).surjective y.1
    refine ⟨(x, t), ht, ?_⟩
    change G (angle (x, t)) = y
    have ha : angle (x, t) = G.symm y := Prod.ext hx rfl
    rw [ha, Diffeomorph.apply_symm_apply]

/-- Given periodic depth graphs and unit-equivariant angular lifts, the
interpolation obeys the unit deck law for descent to the cylinder.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusLift_deck {A B f₀ f₁ : ℝ → ℝ}
    (hA : Periodic A 1) (hB : Periodic B 1)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1) (x t : ℝ) :
    graphAnnulusLift A B f₀ f₁ (x + 1, t) = graphAnnulusLift A B f₀ f₁ (x, t) + (1, 0) := by
  simp [graphAnnulusLift, graphAnnulusAngle_deck hf₀ hf₁ x t, hA _, hB _]

open private cylinderProjection_eq cylinderProjection_translate lift_add_int
  from ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

/-- Given smooth strictly ordered periodic depth graphs and positive smooth
unit-equivariant angular lifts, the descended interpolation maps the closed
cylinder band bijectively onto the graph annulus.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusCylinder_bijOn {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (hAp : Periodic A 1) (hBp : Periodic B 1)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1) :
    BijOn (cylinderDescent (graphAnnulusLift A B f₀ f₁)) (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
      (cylinderProjection '' {q | q.2 ∈ Icc (A q.1) (B q.1)}) := by
  let F := graphAnnulusLift A B f₀ f₁
  have hl := graphAnnulusLift_bijOn hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁
  have hdeck : ∀ x t, t ∈ (univ : Set ℝ) → F (x + 1, t) = F (x, t) + (1, 0) :=
    fun x t _ ↦ graphAnnulusLift_deck hAp hBp hf₀ hf₁ x t
  have he (q : ℝ × ℝ) : cylinderDescent F (cylinderProjection q) = cylinderProjection (F q) :=
    cylinderDescent_projection hdeck q (mem_univ q.2)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    change p.2 ∈ Icc (0 : ℝ) 1 at hq
    exact ⟨F p, hl.mapsTo hq, (he p).symm⟩
  · intro q hq r hr hqr
    obtain ⟨a, rfl⟩ := cylinderProjection_surjective q
    obtain ⟨b, rfl⟩ := cylinderProjection_surjective r
    change a.2 ∈ Icc (0 : ℝ) 1 at hq
    change b.2 ∈ Icc (0 : ℝ) 1 at hr
    rw [he a, he b] at hqr
    obtain ⟨n, hn⟩ := cylinderProjection_eq hqr
    have hnb := lift_add_int hdeck b (mem_univ b.2) n
    have hmem : (b + ((n : ℝ), 0)).2 ∈ Icc (0 : ℝ) 1 := by simpa using hr
    have hab := hl.injOn hq hmem (hn.trans hnb.symm)
    rw [hab, cylinderProjection_translate]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hFq⟩ := hl.surjOn hp
    exact ⟨cylinderProjection q, hq, (he q).trans (congrArg cylinderProjection hFq)⟩

/-- Given periodic depth graphs and unit-equivariant angular lifts, both
boundary phases survive descent with their prescribed graph heights.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusCylinder_endpoints {A B f₀ f₁ : ℝ → ℝ}
    (hA : Periodic A 1) (hB : Periodic B 1)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (x : ℝ) :
    cylinderDescent (graphAnnulusLift A B f₀ f₁) (cylinderProjection (x, 0)) =
        cylinderProjection (f₀ x, A (f₀ x)) ∧
      cylinderDescent (graphAnnulusLift A B f₀ f₁) (cylinderProjection (x, 1)) =
        cylinderProjection (f₁ x, B (f₁ x)) := by
  have hdeck : ∀ x t, t ∈ (univ : Set ℝ) →
      graphAnnulusLift A B f₀ f₁ (x + 1, t) = graphAnnulusLift A B f₀ f₁ (x, t) + (1, 0) :=
    fun x t _ ↦ graphAnnulusLift_deck hA hB hf₀ hf₁ x t
  rw [cylinderDescent_projection hdeck _ (mem_univ _),
    cylinderDescent_projection hdeck _ (mem_univ _),
    (graphAnnulusLift_endpoints A B f₀ f₁ x).1, (graphAnnulusLift_endpoints A B f₀ f₁ x).2]
  exact ⟨rfl, rfl⟩

/-- Given smooth strictly ordered periodic depth graphs and positive smooth
unit-equivariant angular lifts, the closed cylinder band parametrizes the
whole graph annulus as a homeomorphism, with the prescribed interpolation.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def graphAnnulusCylinderHomeomorph {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (hAp : Periodic A 1) (hBp : Periodic B 1)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1) :
    (Prod.snd ⁻¹' Icc (0 : ℝ) 1 : Set (Circle × ℝ)) ≃ₜ
      (cylinderProjection '' {q | q.2 ∈ Icc (A q.1) (B q.1)} : Set (Circle × ℝ)) := by
  let F := graphAnnulusLift A B f₀ f₁
  have hbij := graphAnnulusCylinder_bijOn hA hB hAB hAp hBp h₀ h₁ hd₀ hd₁ hf₀ hf₁
  let e := hbij.equiv
  have hcompact : IsCompact (Prod.snd ⁻¹' Icc (0 : ℝ) 1 : Set (Circle × ℝ)) := by
    rw [show (Prod.snd ⁻¹' Icc (0 : ℝ) 1 : Set (Circle × ℝ)) =
      (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 from by ext q; simp]
    exact isCompact_univ.prod isCompact_Icc
  letI := isCompact_iff_compactSpace.mp hcompact
  have hdeck : ∀ x t, t ∈ (univ : Set ℝ) → F (x + 1, t) = F (x, t) + (1, 0) :=
    fun x t _ ↦ graphAnnulusLift_deck hAp hBp hf₀ hf₁ x t
  have hs : ContDiff ℝ ∞ F := (graphAnnulusAngle_smooth h₀ h₁).prodMk
    ((hA.comp (graphAnnulusAngle_smooth h₀ h₁)).add
      (contDiff_snd.mul ((hB.sub hA).comp (graphAnnulusAngle_smooth h₀ h₁))))
  have hc := (cylinderDescent_smoothOn isOpen_univ hdeck hs.contDiffOn).continuousOn
  have hdom : ContinuousOn (cylinderDescent F) (Prod.snd ⁻¹' Icc (0 : ℝ) 1) :=
    hc.mono (preimage_mono (subset_univ _))
  have he : Continuous e := by
    exact (continuousOn_iff_continuous_domRestrict.mp hdom).subtype_mk _
  exact he.homeoOfEquivCompactToT2

/-- Given smooth strictly ordered periodic depth graphs and positive smooth
unit-equivariant angular lifts, the descended interpolation is a smooth
local diffeomorphism throughout the closed band, including both boundaries.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphAnnulusCylinder_local {A B f₀ f₁ : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
    (hAp : Periodic A 1) (hBp : Periodic B 1)
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (q : Circle × ℝ) (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    IsLocalDiffeomorphAt Cylinder Cylinder ∞ (cylinderDescent (graphAnnulusLift A B f₀ f₁)) q := by
  obtain ⟨⟨x, t⟩, rfl⟩ := cylinderProjection_surjective q
  exact cylinderDescent_local isOpen_univ
    (fun x t _ ↦ graphAnnulusLift_deck hAp hBp hf₀ hf₁ x t) (x, t) (mem_univ t)
    (graphAnnulusLift_local hA hB hAB h₀ h₁ hd₀ hd₁ x hq)

end ExoticS4.KnotBar.SignedDepth
