module

public import Mathlib.RingTheory.Idempotents
public import ExoticS4.Lib.Homological.DGCat.BarProduct

/-!
# First-order reduction of a sewn endomorphism algebra

In X l.7737–7745, 7997–8001, 8080–8087 the infinitesimal ideal of a
cochain-flat bar is the shifted *reduced* bar as a bimodule. On cohomology
its map into the extended bar may acquire a kernel. The degree-zero sheet
still lifts if reduction has image the kernel of the connecting map.
-/

public section

namespace ExoticS4.SewnSheet

variable {A B : Type*} [Ring A] [Ring B]

/-- The connecting derivation of a first-order dg algebra vanishes on a
degree-zero central idempotent (X l.8081–8087). Only Leibniz on its square
and commutation with its own obstruction are needed. -/
theorem obstruction_zero {p b : B} (hp : IsIdempotentElem p)
    (hc : Commute p b) (h : b = p * b + b * p) : b = 0 :=
  have twice : p * b = p * b + p * b := by
    simpa only [← hc.eq, mul_add, ← mul_assoc, hp.eq] using congrArg (p * ·) h
  have hz : p * b = 0 := by simpa using twice.symm
  by simpa only [← hc.eq, hz, add_zero] using h

/-- In the coefficient exact sequence, `i` takes a reduced class to its
infinitesimal multiple. The two action formulas use the same reduced
endomorphism algebra, including its off-diagonal Homs (X l.7997–8001,
8080–8087). Reduction need only hit classes with zero obstruction. -/
theorem centralSheet_of_coefficientSequence (r : A →+* B) (i : B →+ A)
    (ker_eq : ∀ x, r x = 0 ↔ ∃ y, i y = x)
    (left : ∀ x y, x * i y = i (r x * y))
    (right : ∀ y x, i y * x = i (y * r x))
    {p b : B} (hp : IsIdempotentElem p) (hc : ∀ y, Commute p y)
    (leibniz : b = p * b + b * p) (lift : b = 0 → p ∈ r.range) :
    ∃ e, IsIdempotentElem e ∧ r e = p ∧ ∀ x, Commute e x :=
  have nil (x : A) (hx : r x = 0) : IsNilpotent x :=
    match (ker_eq x).mp hx with
    | ⟨y, hy⟩ => ⟨2, calc
        x ^ 2 = x * i y := by rw [hy, pow_two]
        _ = i (r x * y) := left _ _
        _ = 0 := by rw [hx, zero_mul, map_zero]⟩
  match exists_isIdempotentElem_eq_of_ker_isNilpotent r nil p
      (lift (obstruction_zero hp (hc b) leibniz)) hp with
  | ⟨e, he, hred⟩ =>
    have comm_ker (v : A) (hv : r v = 0) : Commute e v :=
      match (ker_eq v).mp hv with
      | ⟨y, hy⟩ => show e * v = v * e from by rw [← hy, left, right, hred, (hc y).eq]
    have central (x : A) : Commute e x :=
      have red : r (e * x - x * e) = 0 := by simp only [map_sub, map_mul, hred, (hc _).eq, sub_self]
      have identity : e * x - x * e = e * (e * x - x * e) + (e * x - x * e) * e := by
        simpa only [mul_sub, sub_mul, ← mul_assoc e e, mul_assoc x e, he.eq, ← mul_assoc]
          using (sub_add_sub_cancel (e * x) (e * x * e) (x * e)).symm
      sub_eq_zero.mp (obstruction_zero he (comm_ker _ red) identity)
    ⟨e, he, hred, central⟩

section Reduction

open GComplex

variable {k : Type} [CommRing k] {I E C : GComplex k}

/-- The kernel on classes is the image of the infinitesimal subcomplex
for a degreewise exact coefficient reduction (X l.7737–7745, 8086–8087).
Surjectivity is only required on chains. -/
theorem reduction_kernel (i : Hom I E) (r : Hom E C) (inj : Function.Injective i.f)
    (sur : Function.Surjective r.f) (exact_at : ∀ z, r.f z = 0 ↔ ∃ y, i.f y = z)
    (v : E.H) : r.mapH v = 0 ↔ ∃ w, i.mapH w = v :=
  match exists_cls v with
  | ⟨x, hx, hclass⟩ =>
    have forward (hz : r.mapH v = 0) : ∃ w, i.mapH w = v :=
      match (C.cls_eq_zero_iff_exists _ (r.map_closed hx)).mp
          ((congrArg r.mapH hclass).trans hz) with
      | ⟨t, ht⟩ =>
        match sur t with
        | ⟨u, hu⟩ =>
          have hred : r.f (x - E.d u) = 0 := by rw [map_sub, r.comm_apply, hu, ht, sub_self]
          match (exact_at _).mp hred with
          | ⟨y, hy⟩ =>
            have hcy : I.d y = 0 := inj (by
              rw [i.comm_apply, hy, map_sub, hx, E.d_d, sub_self, map_zero])
            ⟨I.cls y hcy, (E.cls_eq_of_sub_eq_d (i.map_closed hcy) hx (-u)
              (by rw [map_neg, hy, sub_sub_cancel_left])).trans hclass⟩
    have reverse (w : I.H) : r.mapH (i.mapH w) = 0 :=
      match exists_cls w with
      | ⟨y, hy, hw⟩ =>
        have hzero := (exact_at (i.f y)).mpr ⟨y, rfl⟩
        hw ▸ (C.cls_eq_zero_iff_exists _ (r.map_closed (i.map_closed hy))).mpr
          ⟨0, (map_zero C.d).trans hzero.symm⟩
    ⟨forward, fun ⟨w, hw⟩ => hw ▸ reverse w⟩

end Reduction

section SlotCone

open GComplex

variable {k : Type} [CommRing k] {C I : GComplex k}

/-- Differential on Hom from the regular module to the cone of `η s`
at the localized stage of X l.7973–7984, 8003–8014. Use constant and
infinitesimal coordinates in both cone entries. In the application
`C` is the sewn endomorphism complex and `I` its shift by `η`. -/
def slotConeD (s : Hom C I) (v : (C.V × I.V) × (C.V × I.V)) :
    (C.V × I.V) × (C.V × I.V) :=
  ((-C.d v.1.1, -I.d v.1.2), (C.d v.2.1, s.f v.1.1 + I.d v.2.2))

/-- The two-cell test uses the mapping cone in the same bigraded complexes as
the sewing bar (X l.7973–7984). The jet acts from the ordinary to the
infinitesimal coordinate in the target. -/
abbrev slotCone (s : Hom C I) : GComplex k :=
  cone ((Hom.inr C I).comp (s.comp (Hom.fst C I)))

theorem slotCone_d (s : Hom C I) (v : (C.V × I.V) × (C.V × I.V)) :
    (slotCone s).d v = slotConeD s v :=
  (cone_d_apply ((Hom.inr C I).comp (s.comp (Hom.fst C I))) v.1 v.2).trans
    (Prod.ext rfl (Prod.ext (zero_add _) rfl))

/-- For an inverted first jet, the two entries coupled by the cone
differential bound together (X l.6042–6052, 8003–8014). -/
theorem slotCone_remove_pair (s : Hom C I) (hs : s.QuasiIso)
    {a c : C.V} {b z : I.V} (closed : slotConeD s ((a, b), (c, z)) = 0) :
    ∃ w, slotConeD s w = ((a, 0), (0, z)) :=
  have pair_closed : (cone s).d (a, z) = 0 :=
    (cone_d_apply s a z).trans (congrArg (fun w => (w.1.1, w.2.2)) closed)
  match (s.acyclic_cone hs).cycle_bounds (a, z) pair_closed with
  | ⟨(u, v), huv⟩ =>
    have pair_eq := (cone_d_apply s u v).symm.trans huv
    ⟨((u, 0), (0, v)), by
      simpa only [slotConeD, map_zero, neg_zero] using
        congrArg (fun w : C.V × I.V => ((w.1, (0 : I.V)), ((0 : C.V), w.2))) pair_eq⟩

/-- After removing the coupled entries, the infinitesimal suspended and
constant target entries bound independently. Reduction forgets the former
and retains the latter (X l.7737–7745, 8086–8087). -/
theorem slotCone_normal_bounds (s : Hom C I) (b : I.V) (c : C.V) :
    (∃ w, slotConeD s w = ((0, b), (c, 0))) ↔
      (∃ v, I.d v = b) ∧ (∃ u, C.d u = c) :=
  ⟨fun ⟨w, hw⟩ =>
      ⟨⟨-w.1.2, (map_neg I.d _).trans (congrArg (fun t => t.1.2) hw)⟩,
       ⟨w.2.1, congrArg (fun t => t.2.1) hw⟩⟩,
   fun ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ => ⟨((0, -v), (u, 0)), by simp [slotConeD, hv, hu]⟩⟩

end SlotCone

open DGCat in
/-- On a two-sided sewing bar, place an inverted slot on its incident
module, through a map respecting the other cuff actions (X l.7973–7984,
8003–8014). After sewing, the coupled entries of the perfect probe still
bound together. This uses the full bar differential on both coefficients. -/
theorem bar_slotCone_remove_pair {K : Type} [Field K] {J : DGCat K}
    (M : J.RightModule) {L Lη : J.LeftModule} (s : L.Hom Lη)
    (hs : ∀ u, (s.app u).QuasiIso)
    {a c : (barTensor M L).V} {b z : (barTensor M Lη).V}
    (closed : slotConeD (barMap M s) ((a, b), (c, z)) = 0) :
    ∃ w, (slotCone (barMap M s)).d w = ((a, 0), (0, z)) :=
  (slotCone_remove_pair _ (barMap_quasiIso M s hs) closed).imp fun w hw =>
    (slotCone_d _ w).trans hw

end ExoticS4.SewnSheet
