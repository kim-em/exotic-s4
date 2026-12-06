/-
The cofiber comparison for a split relative augmentation (X l.3808–3811, 8148–8152).
-/
module

public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# The remainder of a split augmentation

For maps `A → B → C` whose composite is a quasi-isomorphism, the cofiber
of `B → C` maps by its suspended projection into the suspension of the
cofiber of `A → B`. This map is a quasi-isomorphism. The construction
uses the two distinguished maps and works over a commutative ring.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B C : GComplex k}

private theorem shift_cone_d (u : Hom A B) (a : A.V) (b : B.V) :
    (cone u).shift.d (a, b) = (A.d a, -u.f a - B.d b) := by
  change -(cone u).d (a, b) = _
  rw [cone_d_apply]
  exact Prod.ext (neg_neg _) ((neg_add _ _).trans (sub_eq_add_neg _ _).symm)

/-- Map the cofiber of the augmentation to the suspended cofiber of the
unit, by projecting onto the module between the two maps (X l.3808–3811). -/
def remainderProjection (u : Hom A B) (v : Hom B C) :
    Hom (cone v) (cone u).shift where
  f := LinearMap.inr k A.V B.V ∘ₗ LinearMap.fst k B.V C.V
  comm := by
    refine LinearMap.ext fun ⟨b, c⟩ => ?_
    change (0, ((cone v).d (b, c)).1) = (cone u).shift.d (0, b)
    rw [cone_d_apply, shift_cone_d, map_zero, map_zero, neg_zero, zero_sub]
  deg_le h q p hp :=
    (mem_cone_deg u).2 ⟨zero_mem _, ((mem_cone_deg v).1 hp).1⟩

private theorem map_boundary_reflect (f : Hom A C) (hf : f.QuasiIso)
    (a : A.V) (ha : A.d a = 0) (c : C.V) (hc : C.d c = f.f a) :
    ∃ s, A.d s = a := by
  have hz : f.mapH (A.cls a ha) = 0 :=
    (f.mapH_cls a ha).trans ((cls_eq_zero_iff_exists C _ _).2 ⟨c, hc⟩)
  exact (cls_eq_zero_iff_exists A a ha).1 (hf.1 (hz.trans (map_zero _).symm))

private theorem map_cycle_lift (f : Hom A C) (hf : f.QuasiIso)
    (c : C.V) (hc : C.d c = 0) :
    ∃ a, A.d a = 0 ∧ ∃ w, C.d w = c - f.f a := by
  obtain ⟨ξ, hξ⟩ := hf.2 (C.cls c hc)
  obtain ⟨a, ha, rfl⟩ := exists_cls ξ
  rw [f.mapH_cls] at hξ
  have h := hξ.symm
  simp only [cls, Submodule.Quotient.eq] at h
  obtain ⟨w, hw⟩ : ∃ w, C.d w = c - f.f a := h
  exact ⟨a, ha, w, hw⟩

private theorem remainderProjection_injective (u : Hom A B) (v : Hom B C)
    (h : (v.comp u).QuasiIso) : Function.Injective (remainderProjection u v).mapH := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun ξ hξ => ?_)
  obtain ⟨⟨b, c⟩, hc, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
  obtain ⟨⟨a, t⟩, ht⟩ := hξ
  change (cone u).shift.d (a, t) = (0, b) at ht
  rw [shift_cone_d] at ht
  have ha : A.d a = 0 := congrArg Prod.fst ht
  have hb : -u.f a - B.d t = b := congrArg Prod.snd ht
  have hvc : v.f b + C.d c = 0 := by
    rw [cone_d_apply] at hc
    exact congrArg Prod.snd hc
  have hvu : C.d (c - v.f t) = (v.comp u).f a := by
    rw [map_sub, ← v.comm_apply, eq_neg_of_add_eq_zero_right hvc, ← hb, map_sub, map_neg]
    change -(-v.f (u.f a) - v.f (B.d t)) - v.f (B.d t) = v.f (u.f a)
    abel
  obtain ⟨s, hs⟩ := map_boundary_reflect (v.comp u) h a ha _ hvu
  let p := u.f s + t
  have hp : -B.d p = b := by
    change -B.d (u.f s + t) = _
    rw [map_add, ← u.comm_apply, hs]
    rw [neg_add, ← sub_eq_add_neg, hb]
  have hcp : C.d (c - v.f p) = 0 := by
    rw [map_sub, ← v.comm_apply, eq_neg_of_add_eq_zero_right hvc, ← hp, map_neg, neg_neg, sub_self]
  obtain ⟨z, hz, w, hw⟩ := map_cycle_lift (v.comp u) h _ hcp
  refine (cls_eq_zero_iff_exists _ _ hc).2 ⟨(p + u.f z, w), ?_⟩
  rw [cone_d_apply]
  refine Prod.ext ?_ ?_
  · change -B.d (p + u.f z) = b
    rw [map_add, ← u.comm_apply, hz, map_zero, add_zero, hp]
  · change v.f (p + u.f z) + C.d w = c
    rw [map_add, hw]
    change v.f p + v.f (u.f z) + (c - v.f p - v.f (u.f z)) = c
    abel

private theorem remainderProjection_surjective (u : Hom A B) (v : Hom B C)
    (h : (v.comp u).QuasiIso) : Function.Surjective (remainderProjection u v).mapH := by
  intro ξ
  obtain ⟨⟨a, b⟩, hb, rfl⟩ := exists_cls ξ
  have hcyc := hb
  rw [shift_cone_d] at hcyc
  have ha : A.d a = 0 := congrArg Prod.fst hcyc
  have hab : -u.f a - B.d b = 0 := congrArg Prod.snd hcyc
  have hbd : B.d b = -u.f a := (sub_eq_zero.mp hab).symm
  have hvc : C.d (-v.f b) = (v.comp u).f a := by
    rw [map_neg, ← v.comm_apply, hbd, map_neg, neg_neg]
    rfl
  obtain ⟨s, hs⟩ := map_boundary_reflect (v.comp u) h a ha _ hvc
  let t := b + u.f s
  have ht : B.d t = 0 := by
    change B.d (b + u.f s) = 0
    rw [map_add, ← u.comm_apply, hs, hbd, neg_add_cancel]
  obtain ⟨z, hz, w, hw⟩ := map_cycle_lift (v.comp u) h (v.f t) (v.map_closed ht)
  have htw : (cone v).d (t - u.f z, -w) = 0 := by
    rw [cone_d_apply]
    refine Prod.ext ?_ ?_
    · change -B.d (t - u.f z) = 0
      rw [map_sub, ht, ← u.comm_apply, hz, map_zero, sub_self, neg_zero]
    · change v.f (t - u.f z) + C.d (-w) = 0
      rw [map_sub, map_neg, hw]
      exact add_neg_cancel _
  refine ⟨(cone v).cls (t - u.f z, -w) htw, ?_⟩
  rw [Hom.mapH_cls]
  symm
  refine cls_eq_of_sub_eq_d _ hb ((remainderProjection u v).map_closed htw) (s - z, 0) ?_
  change (cone u).shift.d (s - z, 0) = (a, b) - (0, t - u.f z)
  rw [shift_cone_d]
  refine Prod.ext ?_ ?_
  · change A.d (s - z) = a - 0
    rw [map_sub, hs, hz]
  · change -u.f (s - z) - B.d 0 = b - (b + u.f s - u.f z)
    rw [map_sub, map_zero]
    abel

/-- If the unit followed by the augmentation is a quasi-isomorphism, the
remainder projection identifies the augmentation cofiber with the shifted
unit cofiber (X l.3808–3811, 8148–8152). -/
theorem remainderProjection_quasiIso (u : Hom A B) (v : Hom B C)
    (h : (v.comp u).QuasiIso) : (remainderProjection u v).QuasiIso :=
  ⟨remainderProjection_injective u v h, remainderProjection_surjective u v h⟩

end ExoticS4.GComplex
