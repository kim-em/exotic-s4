import ExoticS4.Paper.Manifold.SatelliteSmoothGraphAnnulus

/-!
# Global smooth normalization between ordered depth graphs

The angle of the graph interpolation uses the smooth transition as its
weight. The weight stays in the unit interval on the whole real line,
so every angular slice remains an increasing bijection. The physical
depth retains its affine dependence on the original depth fraction
(X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Model := 𝓘(ℝ, ℝ × ℝ)
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Cylinder := Circle × ℝ

open private graphAnnulusAngle_smooth graphAnnulusAngle_deriv_pos graphAnnulusAngle_deck
  from ExoticS4.Paper.Manifold.SatelliteSmoothGraphAnnulus
open private cylinderProjection_eq cylinderProjection_translate lift_add_int
  from ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

/-- Interpolate the boundary angles using a smooth weight that equals zero
below the lower boundary and one above the upper boundary
(X, lines 652–656 and 864–883). -/
def graphCollarAngle (f₀ f₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphAnnulusAngle f₀ f₁ (q.1, Real.smoothTransition q.2)

/-- The globally defined real-angle lift of the graph collar normalization
(X, lines 652–656 and 864–883). -/
def graphCollarLift (A B f₀ f₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let x := graphCollarAngle f₀ f₁ q
  (x, A x + q.2 * (B x - A x))

private theorem graphCollarAngle_smooth {f₀ f₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (graphCollarAngle f₀ f₁) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.smoothTransition q.2) := by fun_prop
  exact (graphAnnulusAngle_smooth h₀ h₁).comp (contDiff_fst.prodMk ht)

private theorem transition_mem_unit (t : ℝ) : (Real.smoothTransition t : ℝ) ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Given smooth unit-equivariant angular lifts with strictly positive
derivatives, the modified angular lift is a bijection at every depth fraction.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def graphCollarAngleEquiv {f₀ f₁ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
    (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
    (t : ℝ) : ℝ ≃ ℝ :=
  Equiv.ofBijective (fun x ↦ graphCollarAngle f₀ f₁ (x, t))
    (graphAnnulusAngle_bijective h₀ h₁ hd₀ hd₁ hf₀ hf₁ (transition_mem_unit t))

section Lift

variable {A B f₀ f₁ : ℝ → ℝ}
variable (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAB : ∀ x, A x < B x)
variable (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
variable (hd₀ : ∀ x, 0 < deriv f₀ x) (hd₁ : ∀ x, 0 < deriv f₁ x)
variable (hf₀ : ∀ x, f₀ (x + 1) = f₀ x + 1) (hf₁ : ∀ x, f₁ (x + 1) = f₁ x + 1)
variable (hAp : Periodic A 1) (hBp : Periodic B 1)

include hA hB hAB h₀ h₁ hd₀ hd₁ in
private theorem graphCollarLift_local :
    IsLocalDiffeomorph Model Model ∞ (graphCollarLift A B f₀ f₁) := by
  rintro ⟨x, t⟩
  let G := graphAnnulusDepth A B hA hB hAB
  let angle (q : ℝ × ℝ) := (graphCollarAngle f₀ f₁ q, q.2)
  have hpos : 0 < deriv (fun z ↦ graphCollarAngle f₀ f₁ (z, t)) x := by
    change 0 < deriv (fun z ↦ graphAnnulusAngle f₀ f₁ (z, Real.smoothTransition t)) x
    exact graphAnnulusAngle_deriv_pos h₀ h₁ hd₀ hd₁ x (transition_mem_unit t)
  have ha : IsLocalDiffeomorphAt Model Model ∞ angle (x, t) :=
    triangular_local isOpen_univ (graphCollarAngle_smooth h₀ h₁).contDiffOn
      contDiff_id.contDiffOn x t (mem_univ t) hpos (by simp)
  exact ha.comp (hg := G.isLocalDiffeomorph (angle (x, t)))

include hA hB hAB in
private theorem graphCollarLift_apply_inverse (y : ℝ × ℝ) :
    let t := (y.2 - A y.1) / (B y.1 - A y.1)
    graphCollarLift A B f₀ f₁ ((graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ t).symm y.1, t)
      = y := by
  let G := graphAnnulusDepth A B hA hB hAB
  let t := (G.symm y).2
  let E := graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ t
  change G (E (E.symm y.1), t) = y
  rw [E.apply_symm_apply]
  exact G.apply_symm_apply y

include hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ in
private theorem graphCollarLift_bijective :
    Bijective (graphCollarLift A B f₀ f₁) := by
  constructor
  · intro p q hpq
    let G := graphAnnulusDepth A B hA hB hAB
    let angle (q : ℝ × ℝ) := (graphCollarAngle f₀ f₁ q, q.2)
    have h := G.injective (show G (angle p) = G (angle q) from hpq)
    have ht := congrArg Prod.snd h
    change p.2 = q.2 at ht
    let E := graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ p.2
    have he : E p.1 = E q.1 := by
      change graphCollarAngle f₀ f₁ (p.1, p.2) = graphCollarAngle f₀ f₁ (q.1, p.2)
      have hangle := congrArg Prod.fst h
      change graphCollarAngle f₀ f₁ p = graphCollarAngle f₀ f₁ q at hangle
      exact hangle.trans (congrArg (fun t ↦ graphCollarAngle f₀ f₁ (q.1, t)) ht.symm)
    exact Prod.ext (E.injective he) ht
  · intro y
    let t := (y.2 - A y.1) / (B y.1 - A y.1)
    exact ⟨((graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ t).symm y.1, t),
      graphCollarLift_apply_inverse hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ y⟩

include hf₀ hf₁ hAp hBp in
private theorem graphCollarLift_deck (x t : ℝ) :
    graphCollarLift A B f₀ f₁ (x + 1, t) = graphCollarLift A B f₀ f₁ (x, t) + (1, 0) := by
  have h := graphAnnulusAngle_deck hf₀ hf₁ x (Real.smoothTransition t)
  simp [graphCollarLift, graphCollarAngle, h, hAp _, hBp _]

include hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp in
private theorem graphCollarCylinder_local :
    IsLocalDiffeomorph CylinderModel CylinderModel ∞
      (cylinderDescent (graphCollarLift A B f₀ f₁)) := by
  intro q
  obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
  exact cylinderDescent_local isOpen_univ
    (fun x t _ ↦ graphCollarLift_deck hf₀ hf₁ hAp hBp x t) p (mem_univ _)
    (graphCollarLift_local hA hB hAB h₀ h₁ hd₀ hd₁ p)

include hf₀ hf₁ hAp hBp in
private theorem graphCollarCylinder_projection (p : ℝ × ℝ) :
    cylinderDescent (graphCollarLift A B f₀ f₁) (cylinderProjection p) =
      cylinderProjection (graphCollarLift A B f₀ f₁ p) :=
  cylinderDescent_projection (S := univ)
    (fun x t _ ↦ graphCollarLift_deck hf₀ hf₁ hAp hBp x t) p (mem_univ _)

include hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp in
private theorem graphCollarCylinder_bijective :
    Bijective (cylinderDescent (graphCollarLift A B f₀ f₁)) := by
  let F := graphCollarLift A B f₀ f₁
  have hd : ∀ x t, t ∈ (univ : Set ℝ) → F (x + 1, t) = F (x, t) + (1, 0) :=
    fun x t _ ↦ graphCollarLift_deck hf₀ hf₁ hAp hBp x t
  have hb := graphCollarLift_bijective hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁
  have he := graphCollarCylinder_projection hf₀ hf₁ hAp hBp
  refine ⟨?_, ?_⟩
  · intro q r hqr
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    obtain ⟨s, rfl⟩ := cylinderProjection_surjective r
    rw [he p, he s] at hqr
    obtain ⟨n, hn⟩ := cylinderProjection_eq hqr
    have hF := lift_add_int hd s (mem_univ _) n
    rw [hb.injective (hn.trans hF.symm), cylinderProjection_translate]
  · intro q
    obtain ⟨y, rfl⟩ := cylinderProjection_surjective q
    obtain ⟨p, hp⟩ := hb.surjective y
    exact ⟨cylinderProjection p, (he p).trans (congrArg cylinderProjection hp)⟩

/-- Given two smooth strictly ordered periodic depth graphs and two smooth
unit-equivariant angular lifts with positive derivatives, define the global
smooth cylinder normalization between the graphs.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
def graphCollarCylinderDiffeomorph : Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder :=
  (graphCollarCylinder_local hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp).diffeomorphOfBijective
    (graphCollarCylinder_bijective hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp)

/-- Given the smooth ordered periodic graphs and positive unit-equivariant
angular lifts, the normalization has the exact prescribed angle lift and
physical depth at every cylinder point.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphCollarCylinderDiffeomorph_projection (p : ℝ × ℝ) :
    graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
      (cylinderProjection p) = cylinderProjection (graphCollarLift A B f₀ f₁ p) := by
  have hloc := graphCollarCylinder_local hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
  have hbij := graphCollarCylinder_bijective hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
  exact (congrFun (hloc.coe_diffeomorphOfBijective hbij) (cylinderProjection p)).trans
    (graphCollarCylinder_projection hf₀ hf₁ hAp hBp p)

/-- Given the smooth ordered periodic graphs and positive unit-equivariant
angular lifts, recover the normalized depth by affine division and invert
the corresponding angular slice at every physical height.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphCollarCylinderDiffeomorph_symm_projection (y : ℝ × ℝ) :
    let t := (y.2 - A y.1) / (B y.1 - A y.1)
    (graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp).symm
      (cylinderProjection y) =
        cylinderProjection ((graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ t).symm y.1, t) := by
  let D := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
  let t := (y.2 - A y.1) / (B y.1 - A y.1)
  let p := ((graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ t).symm y.1, t)
  change D.symm (cylinderProjection y) = cylinderProjection p
  apply D.injective
  have hF := graphCollarLift_apply_inverse hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ y
  have h : D (cylinderProjection p) = cylinderProjection y :=
    (graphCollarCylinderDiffeomorph_projection hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp p).trans
      (congrArg cylinderProjection hF)
  exact (D.apply_symm_apply _).trans h.symm

/-- Given the smooth ordered periodic graphs and positive unit-equivariant
angular lifts, at and beyond either boundary the corresponding angular phase
is constant in normalized depth, with the original affine depth formula.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphCollarCylinderDiffeomorph_exterior (x t : ℝ) :
    let D := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
    (t ≤ 0 → D (cylinderProjection (x, t)) =
      cylinderProjection (f₀ x, A (f₀ x) + t * (B (f₀ x) - A (f₀ x)))) ∧
    (1 ≤ t → D (cylinderProjection (x, t)) =
      cylinderProjection (f₁ x, A (f₁ x) + t * (B (f₁ x) - A (f₁ x)))) := by
  dsimp only
  rw [graphCollarCylinderDiffeomorph_projection]
  constructor
  · intro h
    simp [graphCollarLift, graphCollarAngle, graphAnnulusAngle,
      Real.smoothTransition.zero_of_nonpos h]
  · intro h
    simp [graphCollarLift, graphCollarAngle, graphAnnulusAngle,
      Real.smoothTransition.one_of_one_le h]

/-- Given the smooth ordered periodic graphs and positive unit-equivariant
angular lifts, the normalized closed cylinder band maps onto exactly the
closed region between the graphs.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem graphCollarCylinderDiffeomorph_image_band :
    graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp ''
      (Prod.snd ⁻¹' Icc (0 : ℝ) 1 : Set Cylinder) =
      cylinderProjection '' {q | q.2 ∈ Icc (A q.1) (B q.1)} := by
  let D := graphCollarCylinderDiffeomorph hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp
  change D '' _ = _
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    change p.2 ∈ Icc (0 : ℝ) 1 at hq
    refine ⟨graphCollarLift A B f₀ f₁ p, ?_,
      (graphCollarCylinderDiffeomorph_projection hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp p).symm⟩
    let x := graphCollarAngle f₀ f₁ p
    have h := sub_nonneg.mpr (hAB x).le
    change A x + p.2 * (B x - A x) ∈ Icc (A x) (B x)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hq.1 h),
      by linarith [mul_le_mul_of_nonneg_right hq.2 h]⟩
  · rintro ⟨p, hp, rfl⟩
    let t := (p.2 - A p.1) / (B p.1 - A p.1)
    have hpos := sub_pos.mpr (hAB p.1)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hp.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hp.2 _)⟩
    refine ⟨D.symm (cylinderProjection p), ?_, D.apply_symm_apply _⟩
    change (D.symm (cylinderProjection p)).2 ∈ Icc (0 : ℝ) 1
    rw [show D.symm (cylinderProjection p) =
        cylinderProjection ((graphCollarAngleEquiv h₀ h₁ hd₀ hd₁ hf₀ hf₁ t).symm p.1, t) from
      graphCollarCylinderDiffeomorph_symm_projection
        hA hB hAB h₀ h₁ hd₀ hd₁ hf₀ hf₁ hAp hBp p]
    exact ht

end Lift

end ExoticS4.KnotBar.SignedDepth
