/- Checkerboard jumps across the actual regular arcs (F l.1189–1195). -/
module

public import ExoticS4.Lib.Movie.SmoothLinkWinding

/-!
# Checkerboard change across a regular projected arc

A regular arc point is a source point whose projected image has exactly one
preimage in the whole original link. The normal jump is computed for that
component in an angular period with the point in its interior. All other
components have constant winding number in a disk about the same point.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function Filter TauCeti
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- A point of an actual arc away from every projected crossing. Uniqueness
is in the entire disjoint union of component circles (F l.1189–1195). -/
def IsRegularArcPoint (x : Parameter L) : Prop :=
  ∀ y : Parameter L, complexPoint L p y = complexPoint L p x → y = x

/-- The actual positive blue tangent in complex planar coordinates
(F l.1189–1195). -/
def complexVelocity (x : Parameter L) : ℂ :=
  Complex.equivRealProdCLM.symm (blueVelocity L p x)

/-- The actual tangent never vanishes, with no extra regularity hypothesis
(F l.1189–1195). -/
theorem complexVelocity_ne_zero (x : Parameter L) : complexVelocity L p x ≠ 0 :=
  fun h => blueVelocity_ne_zero L p x
    (Complex.equivRealProdCLM.symm.injective (h.trans (map_zero _).symm))

/-- The positive angular derivative is the original blue tangent
(F l.1189–1195). -/
theorem hasDerivAt_angularComponent (x : Parameter L) :
    HasDerivAt (angularComponent L p x.1) (complexVelocity L p x) (Complex.arg x.2) :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt _
    ((contMDiff_iff_contDiff.mp ((contMDiff_projectedPoint L p x.1).comp
      contMDiff_circleExp)).differentiable (by simp) _).hasDerivAt

/-- The chosen angular lift maps to the actual source point, including at
the principal-argument cut (F l.1189–1195). -/
theorem angularComponent_arg (x : Parameter L) :
    angularComponent L p x.1 (Complex.arg x.2) = complexPoint L p x := by
  simp only [angularComponent, Circle.exp_arg, Sigma.eta]

/-- In a full period centered at a regular arc point, that point is visited
exactly once. Self-crossings elsewhere are allowed (F l.1189–1195). -/
theorem angularComponent_eq_iff_at_regular {x : Parameter L} (hx : IsRegularArcPoint L p x)
    {t : ℝ} (ht : t ∈ Icc (Complex.arg x.2 - Real.pi) (Complex.arg x.2 + Real.pi))
    (heq : angularComponent L p x.1 t = complexPoint L p x) : t = Complex.arg x.2 := by
  have he : Circle.exp t = Circle.exp (Complex.arg x.2) :=
    (congrArg Sigma.snd (hx ⟨x.1, Circle.exp t⟩ heq)).trans (Circle.exp_arg x.2).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he
  have hb : (-1 : ℝ) < n ∧ (n : ℝ) < 1 :=
    ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hbi : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hb
  simpa only [show n = 0 by omega, Int.cast_zero, zero_mul, add_zero] using hn

/-- The component through a regular arc point has exact winding-number
jump `+1` from its right normal to its left normal. Both test points miss
the entire component, even when it has self-crossings elsewhere
(F l.1189–1195). -/
theorem eventually_component_winding_jump {x : Parameter L} (hx : IsRegularArcPoint L p x) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∀ z : Circle, complexPoint L p ⟨x.1, z⟩ ≠
        complexPoint L p x + h • (Complex.I * complexVelocity L p x)) ∧
      (∀ z : Circle, complexPoint L p ⟨x.1, z⟩ ≠
        complexPoint L p x - h • (Complex.I * complexVelocity L p x)) ∧
      Contour.windingNumber (angularComponent L p x.1)
          (Complex.arg x.2 - Real.pi) (Complex.arg x.2 - Real.pi + 2 * Real.pi)
          (complexPoint L p x + h • (Complex.I * complexVelocity L p x)) =
        Contour.windingNumber (angularComponent L p x.1)
          (Complex.arg x.2 - Real.pi) (Complex.arg x.2 - Real.pi + 2 * Real.pi)
          (complexPoint L p x - h • (Complex.I * complexVelocity L p x)) + 1 := by
  have hj :=
    AbsolutelyContinuousOnInterval.eventually_windingNumber_add_I_mul_eq_add_one_of_forall_eq
    (by linarith [Real.pi_pos])
    (absolutelyContinuous_angularComponent L p x.1
      (Complex.arg x.2 - Real.pi) (Complex.arg x.2 - Real.pi + 2 * Real.pi))
    (by simpa only [periodic_angularComponent] using
      (periodic_angularComponent L p x.1 (Complex.arg x.2 - Real.pi)).symm)
    (show Complex.arg x.2 ∈ Ioo (Complex.arg x.2 - Real.pi)
      (Complex.arg x.2 - Real.pi + 2 * Real.pi) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (hasDerivAt_angularComponent L p x) (complexVelocity_ne_zero L p x)
    (fun t ht heq => angularComponent_eq_iff_at_regular L p hx
      ⟨ht.1, by linarith [ht.2]⟩ (heq.trans (angularComponent_arg L p x)))
  simpa only [angularComponent_arg,
    uIcc_of_le (show Complex.arg x.2 - Real.pi ≤
      Complex.arg x.2 - Real.pi + 2 * Real.pi by linarith [Real.pi_pos]),
    image_angularComponent_period, mem_range, not_exists] using hj

/-- Every other component has zero jump across a regular arc point, and
both normal points miss that entire component (F l.1189–1195). -/
theorem eventually_other_component_winding_eq {x : Parameter L} (hx : IsRegularArcPoint L p x)
    (i : Fin (SphericalLinkCircles.count L)) (hi : i ≠ x.1) :
    ∀ᶠ h : ℝ in 𝓝 0,
      (∀ z : Circle, complexPoint L p ⟨i, z⟩ ≠
        complexPoint L p x + h • (Complex.I * complexVelocity L p x)) ∧
      (∀ z : Circle, complexPoint L p ⟨i, z⟩ ≠
        complexPoint L p x - h • (Complex.I * complexVelocity L p x)) ∧
      Contour.windingNumber (angularComponent L p i) 0 (2 * Real.pi)
          (complexPoint L p x + h • (Complex.I * complexVelocity L p x)) =
        Contour.windingNumber (angularComponent L p i) 0 (2 * Real.pi)
          (complexPoint L p x - h • (Complex.I * complexVelocity L p x)) := by
  obtain ⟨r, hr, hball⟩ := exists_component_winding_neighborhood L p i (complexPoint L p x)
    (fun z heq => hi (congrArg Sigma.fst (hx ⟨i, z⟩ heq)))
  have hp : Tendsto (fun h : ℝ => complexPoint L p x + h • (Complex.I * complexVelocity L p x))
      (𝓝 0) (𝓝 (complexPoint L p x)) := by
    simpa using (show Continuous (fun h : ℝ =>
      complexPoint L p x + h • (Complex.I * complexVelocity L p x)) from
        continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
  have hn : Tendsto (fun h : ℝ => complexPoint L p x - h • (Complex.I * complexVelocity L p x))
      (𝓝 0) (𝓝 (complexPoint L p x)) := by
    simpa using (show Continuous (fun h : ℝ =>
      complexPoint L p x - h • (Complex.I * complexVelocity L p x)) from
        continuous_const.sub (continuous_id.smul continuous_const)).tendsto 0
  exact (hp.eventually (Metric.ball_mem_nhds _ hr)).mp
    ((hn.eventually (Metric.ball_mem_nhds _ hr)).mono fun h hneg hpos =>
      ⟨(hball _ hpos).1, (hball _ hneg).1,
        (hball _ hpos).2.trans (hball _ hneg).2.symm⟩)

/-- Across every regular arc of the entire actual projection the integral
region index on the left is the index on the right plus one. Membership in
the full link complement is proved for both normal points
(F l.1189–1195). -/
theorem eventually_regionIndex_jump {x : Parameter L} (hx : IsRegularArcPoint L p x) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ (hp : ∀ y : Parameter L, complexPoint L p y ≠
          complexPoint L p x + h • (Complex.I * complexVelocity L p x))
        (hn : ∀ y : Parameter L, complexPoint L p y ≠
          complexPoint L p x - h • (Complex.I * complexVelocity L p x)),
        regionIndex L p ⟨_, hp⟩ = regionIndex L p ⟨_, hn⟩ + 1 := by
  have ho := (eventually_all (l := 𝓝[>] (0 : ℝ))).mpr (fun i : Fin (SphericalLinkCircles.count L) =>
    eventually_all.mpr (fun hi : i ≠ x.1 =>
      (eventually_other_component_winding_eq L p hx i hi).filter_mono nhdsWithin_le_nhds))
  filter_upwards [eventually_component_winding_jump L p hx, ho] with h hj hother
  have hp : ∀ y : Parameter L, complexPoint L p y ≠
      complexPoint L p x + h • (Complex.I * complexVelocity L p x) :=
    fun ⟨i, z⟩ => if he : i = x.1 then he.symm ▸ hj.1 z else (hother i he).1 z
  have hn : ∀ y : Parameter L, complexPoint L p y ≠
      complexPoint L p x - h • (Complex.I * complexVelocity L p x) :=
    fun ⟨i, z⟩ => if he : i = x.1 then he.symm ▸ hj.2.1 z else (hother i he).2.1 z
  have he (i : Fin (SphericalLinkCircles.count L)) :
      ((componentDirections L p i).curry ⟨_, hp⟩).circleDegree =
        ((componentDirections L p i).curry ⟨_, hn⟩).circleDegree + if i = x.1 then 1 else 0 := by
    by_cases hi : i = x.1
    · have hc := hj.2.2
      rw [windingNumber_angularComponent L p x.1 ⟨_, hp⟩,
        windingNumber_angularComponent L p x.1 ⟨_, hn⟩] at hc
      simp only [hi, ↓reduceIte]
      exact_mod_cast hc
    · have hc := (hother i hi).2.2
      rw [show 2 * Real.pi = 0 + 2 * Real.pi by ring,
        windingNumber_angularComponent L p i ⟨_, hp⟩,
        windingNumber_angularComponent L p i ⟨_, hn⟩] at hc
      simp only [hi, ↓reduceIte, add_zero]
      exact_mod_cast hc
  refine ⟨hp, hn, ?_⟩
  simpa only [regionIndex, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] using congrArg (fun f : Fin (SphericalLinkCircles.count L) → ℤ => ∑ i, f i)
      (funext he)

/-- The integral index gives opposite checkerboard colors across every
regular arc, at all sufficiently small positive normal distances. The left
index is one greater; its parity therefore differs by one in `ZMod 2`
(F l.1189–1195). -/
theorem exists_checkerboard_jump {x : Parameter L} (hx : IsRegularArcPoint L p x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Ioo (0 : ℝ) ε,
      ∃ (hp : ∀ y : Parameter L, complexPoint L p y ≠
          complexPoint L p x + h • (Complex.I * complexVelocity L p x))
        (hn : ∀ y : Parameter L, complexPoint L p y ≠
          complexPoint L p x - h • (Complex.I * complexVelocity L p x)),
        regionIndex L p ⟨_, hp⟩ = regionIndex L p ⟨_, hn⟩ + 1 ∧
        regionParity L p ⟨_, hp⟩ = regionParity L p ⟨_, hn⟩ + 1 ∧
        regionParity L p ⟨_, hp⟩ ≠ regionParity L p ⟨_, hn⟩ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_regionIndex_jump L p hx)
  refine ⟨ε, hε, fun h hh => ?_⟩
  obtain ⟨hp, hn, he⟩ := hball
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hh.1] using hh.2, hh.1⟩
  have hc : regionParity L p ⟨_, hp⟩ = regionParity L p ⟨_, hn⟩ + 1 := by
    simpa only [regionParity, Int.cast_add, Int.cast_one] using
      congrArg (fun n : ℤ => (n : ZMod 2)) he
  exact ⟨hp, hn, he, hc, fun hn => one_ne_zero
    ((add_left_cancel (hc.symm.trans (hn.trans (add_zero _).symm)) : (1 : ZMod 2) = 0))⟩

/-- Removing the actual finite crossing sheets leaves only regular arc
points. No independent injectivity hypothesis on the remaining arcs is
required (F l.1189–1195). -/
theorem isRegularArcPoint_of_ne_crossing {x : Parameter L}
    (h : ∀ c : Crossing L p, x ≠ overSheet c ∧ x ≠ underSheet c) :
    IsRegularArcPoint L p x := by
  intro y heq
  by_contra hne
  obtain ⟨c, hc⟩ := exists_crossing L p (Ne.symm hne)
    (Complex.equivRealProdCLM.symm.injective heq).symm
  exact hc.elim (fun he => (h c).1 he.1.symm) (fun he => (h c).2 he.2.symm)

/-- Every source point is either on a regular arc or one of the two
specified sheets of an actual physical crossing (F l.1189–1195). -/
theorem regular_or_crossing (x : Parameter L) :
    IsRegularArcPoint L p x ∨ ∃ c : Crossing L p, x = overSheet c ∨ x = underSheet c := by
  by_cases h : ∃ c : Crossing L p, x = overSheet c ∨ x = underSheet c
  · exact Or.inr h
  · exact Or.inl (isRegularArcPoint_of_ne_crossing L p fun c =>
      ⟨fun he => h ⟨c, Or.inl he⟩, fun he => h ⟨c, Or.inr he⟩⟩)

/-- Only finitely many original source points fail to lie on regular arcs;
they belong to the actual finite set of crossing sheets
(F l.1189–1195). -/
theorem finite_nonregularArcPoints : {x : Parameter L | ¬IsRegularArcPoint L p x}.Finite :=
  ((finite_range (fun c : Crossing L p => overSheet c)).union
    (finite_range (fun c : Crossing L p => underSheet c))).subset fun x hx =>
      (regular_or_crossing L p x).elim (fun hr => (hx hr).elim)
        (fun ⟨c, hc⟩ => hc.elim (fun he => Or.inl ⟨c, he.symm⟩)
          (fun he => Or.inr ⟨c, he.symm⟩))

/-- The regular arcs form an open subset of the entire original source;
no separate genericity hypothesis is needed (F l.1189–1195). -/
theorem isOpen_regularArcPoints : IsOpen {x : Parameter L | IsRegularArcPoint L p x} := by
  simpa only [compl_ofPred, not_not] using (finite_nonregularArcPoints L p).isClosed.isOpen_compl

end ExoticS4.Movie.SmoothSphericalCrossings
