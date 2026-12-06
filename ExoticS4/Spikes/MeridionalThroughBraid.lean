module

public import ExoticS4.Spikes.MeridionalCylinderReading
public import TauCeti.Topology.Circle.Degree.Disc
public import TauCeti.Topology.Circle.FreeLoop

/-!
# The relative winding of the two through strands

F 1317–1325, 1346–1350, 2836–2847 and X 1748–1760. Carry the ordered
positive and negative feet around the longitude. Every meridional
movie-time slice of their cylinder has the nested matching. The transverse
difference of the two feet also has a winding number. It can distinguish
two such braids even when both bank matchings and transverse signs agree.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MeridionalThroughBraid

open Set TauCeti Annular.MeridionalCut MeridionalCylinderReading AnnularSaddles
open scoped unitInterval

/-- The two ordered transverse positions along the longitude. The fixed
opposite signs distinguish the two strands (X 1748–1756). -/
structure TwoStrands where
  /-- The positively cooriented foot along the longitude. -/
  positive : C(Circle, Disk)
  /-- The negatively cooriented foot along the longitude. -/
  negative : C(Circle, Disk)
  disjoint : ∀ z, positive z ≠ negative z

/-- The normal equation of the moving pair uses the original signed
four-foot cylinder in each transverse slice (F 2836–2847). -/
def TwoStrands.cylinder (B : TwoStrands) : SurfaceData (I × SolidTorus) where
  carrier := {w | w.2.2 = B.positive w.2.1 ∨ w.2.2 = B.negative w.2.1}
  f w := (coreCylinder (B.positive w.2.1) (B.negative w.2.1)).f w

/-- At each longitude the matching read from the actual carrier is nested
for any two disjoint through strands (X 1752–1760, 3982–3996). -/
theorem TwoStrands.matching (B : TwoStrands) (z : Circle) (a : Matching 2) :
    (∀ i, JoinedIn ((fun v : I × Disk => (v.1, z, v.2)) ⁻¹' B.cylinder.carrier)
      (foot (B.positive z) (B.negative z) i) (foot (B.positive z) (B.negative z) (a.σ i))) ↔
      a = nested :=
  matching_iff (B.disjoint z) z a

/-- The two transverse Jacobians at every longitude have the signed
coorientation used for the bank readings (X 1744–1756). -/
theorem TwoStrands.signed_feet (B : TwoStrands) (z : Circle) :
    let p : ℂ := B.positive z
    let q : ℂ := B.negative z
    0 < (fderiv ℝ (pairEquation p q) p).toLinearMap.det ∧
      (fderiv ℝ (pairEquation p q) q).toLinearMap.det < 0 := by
  have h := Subtype.coe_ne_coe.mpr (B.disjoint z)
  obtain ⟨hp, hq⟩ := pairEquation_determinants h
  dsimp only
  rw [hp, hq]
  exact ⟨Complex.normSq_pos.mpr (sub_ne_zero.mpr h),
    neg_neg_of_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr h.symm))⟩

/-- A two-foot test braid with one moving positive foot at radius one half
and the negative foot at the origin. Both feet are interior (F 1317–1325). -/
def phaseBraid (u : C(Circle, Circle)) : TwoStrands where
  positive := ⟨fun z => ⟨(u z : ℂ) / 2, by simp [Metric.mem_closedBall]; norm_num⟩,
    by fun_prop⟩
  negative := ContinuousMap.const _ ⟨0, by simp⟩
  disjoint z := fun h => (div_ne_zero (Circle.coe_ne_zero _) (by norm_num : (2 : ℂ) ≠ 0))
    (congrArg Subtype.val h)

/-- A motion through disjoint ordered sections preserves the winding of
their transverse separation. The two strands may both move during the
comparison (F 1317–1325, 1346–1350). -/
theorem phase_degree {u v : C(Circle, Circle)} (pos neg : C(I × Circle, Disk))
    (distinct : ∀ w, pos w ≠ neg w)
    (p₀ : ∀ z, pos (0, z) = (phaseBraid u).positive z)
    (n₀ : ∀ z, neg (0, z) = (phaseBraid u).negative z)
    (p₁ : ∀ z, pos (1, z) = (phaseBraid v).positive z)
    (n₁ : ∀ z, neg (1, z) = (phaseBraid v).negative z) :
    Circle.degree u.toBasedLoop = Circle.degree v.toBasedLoop := by
  let F : C(I × Circle, ℂ) := ⟨fun w => (pos w : ℂ) - (neg w : ℂ), by fun_prop⟩
  apply Circle.degree_toBasedLoop_eq_of_homotopy_div_norm F
  · exact fun w => sub_ne_zero.mpr (fun h => distinct w (Subtype.ext h))
  · intro z
    simp [F, p₀, n₀, phaseBraid]
  · intro z
    simp [F, p₁, n₁, phaseBraid]

/-- Within the radius-one-half two-strand chart the winding test is
complete. Equality of winding constructs a motion of the physical ordered
sections. Necessity allows the negative strand to move as well
(F 1317–1325, 1346–1350). -/
theorem phase_motion_iff (u v : C(Circle, Circle)) :
    (∃ pos neg : C(I × Circle, Disk), (∀ w, pos w ≠ neg w) ∧
      (∀ z, pos (0, z) = (phaseBraid u).positive z) ∧
      (∀ z, neg (0, z) = (phaseBraid u).negative z) ∧
      (∀ z, pos (1, z) = (phaseBraid v).positive z) ∧
      (∀ z, neg (1, z) = (phaseBraid v).negative z)) ↔ u.circleDegree = v.circleDegree := by
  constructor
  · rintro ⟨pos, neg, h, p₀, n₀, p₁, n₁⟩
    rw [u.circleDegree_eq_degree u.toBasedLoop u.toBasedLoop_apply,
      v.circleDegree_eq_degree v.toBasedLoop v.toBasedLoop_apply]
    exact phase_degree pos neg h p₀ n₀ p₁ n₁
  · intro h
    let e := Circle.freeLoopHomotopyEquiv
    have hj : Joined (e u) (e v) := by
      rw [Circle.freeLoopHomotopyEquiv_apply, Circle.freeLoopHomotopyEquiv_apply, h]
      exact (Joined.refl _).prod (PathConnectedSpace.joined _ _)
    obtain ⟨H⟩ := e.left_inv
    have j₀ : Joined (e.symm (e u)) u := ⟨H.evalAt u⟩
    have j₁ : Joined (e.symm (e v)) v := ⟨H.evalAt v⟩
    obtain ⟨γ⟩ := (j₀.symm.trans (hj.map e.symm.continuous)).trans j₁
    let phases := γ.toContinuousMap.uncurry
    let half : C(Circle, Disk) := (phaseBraid (ContinuousMap.id Circle)).positive
    refine ⟨half.comp phases, ContinuousMap.const _ ⟨0, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun w => (phaseBraid (γ w.1)).disjoint w.2
    · intro z
      change (phaseBraid (γ 0)).positive z = _
      rw [γ.source]
    · exact fun _ => rfl
    · intro z
      change (phaseBraid (γ 1)).positive z = _
      rw [γ.target]
    · exact fun _ => rfl

/-- The stationary and once-turning ordered through braids have the same
nested matching at every longitude but admit no motion through disjoint
ordered sections relative to these endpoints (F 1317–1325, 1346–1350). -/
theorem no_stationary_to_turn (pos neg : C(I × Circle, Disk)) (distinct : ∀ w, pos w ≠ neg w)
    (p₀ : ∀ z, pos (0, z) = (phaseBraid (ContinuousMap.const _ 1)).positive z)
    (n₀ : ∀ z, neg (0, z) = (phaseBraid (ContinuousMap.const _ 1)).negative z)
    (p₁ : ∀ z, pos (1, z) = (phaseBraid (ContinuousMap.id _)).positive z)
    (n₁ : ∀ z, neg (1, z) = (phaseBraid (ContinuousMap.id _)).negative z) : False := by
  have h := phase_degree pos neg distinct p₀ n₀ p₁ n₁
  have hz := Circle.degree_congr (ContinuousMap.const Circle (1 : Circle)).toBasedLoop
    (Path.refl 1) (fun t => by
      rw [ContinuousMap.toBasedLoop_apply, ContinuousMap.const_apply, Path.refl_apply])
  have ho := Circle.degree_congr (ContinuousMap.id Circle).toBasedLoop Circle.expLoop (fun t => by
    rw [ContinuousMap.toBasedLoop_apply, ContinuousMap.id_apply, unitToCircle_apply,
      Circle.expLoop_apply])
  rw [hz, ho, Circle.degree_refl, Circle.degree_expLoop] at h
  exact zero_ne_one h

end ExoticS4.Spikes.MeridionalThroughBraid
