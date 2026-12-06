module

public import ExoticS4.Lib.Homological.DGCat.Basic

/-!
# The Hom differential for graded curved disk passages

F 1628–1634 and 1734–1745. A perturbation of bidegree (1,0) changes the
differential on every disk coupon. Keeping both internal differentials and
the parity of the coupon gives the difference of the two curvatures upon
squaring. Equal port potentials therefore give an ordinary bigraded Hom
complex. This is the calculation for graded disk entries once their movie
and boundary potential have been specified.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra.GradedPassage

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The degree-(1,0) perturbation of a disk complex in F 1628–1631. -/
structure Twist (a : C.Obj) where
  /-- The perturbing endomorphism added to the original disk differential. -/
  entry : (C.Hom a a).V
  degree : entry ∈ (C.Hom a a).deg 1 0

variable {a b c : C.Obj} (A : Twist a) (B : Twist b) (D : Twist c)

/-- The Maurer–Cartan curvature of the perturbed object (F 1628–1631). -/
def curvature (A : Twist a) : (C.Hom a a).V :=
  (C.Hom a a).d A.entry + C.compL a a a A.entry A.entry

/-- The perturbed differential on the full bigraded Hom, including
inhomogeneous sums of coupons (F 1628–1634). -/
def differential : (C.Hom a b).V →ₗ[k] (C.Hom a b).V :=
  (C.Hom a b).d + C.compL a b b B.entry -
    (C.compL a a b).flip A.entry ∘ₗ (C.Hom a b).sgn

/-- Squaring gives the difference of the two port actions in every
quantum degree (F 1628–1634). -/
theorem differential_sq (f : (C.Hom a b).V) :
    differential A B (differential A B f) =
      C.compL a b b (curvature B) f - C.compL a a b f (curvature A) := by
  have sA : (C.Hom a a).sgn A.entry = -A.entry := by
    simpa using (C.Hom a a).sgn_deg 1 0 A.entry A.degree
  have sB : (C.Hom b b).sgn B.entry = -B.entry := by
    simpa using (C.Hom b b).sgn_deg 1 0 B.entry B.degree
  simp only [differential, curvature, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, C.d_compL, C.sgn_compL, GComplex.d_sgn, GComplex.sgn_sgn,
    sA, sB, map_neg, LinearMap.neg_apply, C.compL_assoc, GComplex.d_d]
  abel

/-- Composition of perturbed movie coupons obeys the graded Leibniz
identity including all three disk perturbations (F 1628–1634, 1734–1745). -/
theorem differential_comp (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    differential A D (C.compL a b c g f) =
      C.compL a b c (differential B D g) f +
      C.compL a b c ((C.Hom b c).sgn g) (differential A B f) := by
  simp only [differential, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, C.d_compL, C.sgn_compL, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, C.compL_assoc]
  abel

/-- The entire graded coupon space with the deformed differential when the
two curvature actions coincide (F 1628–1634). -/
def homComplex (same : ∀ f, C.compL a b b (curvature B) f = C.compL a a b f (curvature A)) :
    GComplex k where
  __ := C.Hom a b
  d := differential A B
  d_sq := LinearMap.ext fun f => (differential_sq A B f).trans (sub_eq_zero.mpr (same f))
  d_deg h q f hf := sub_mem (add_mem ((C.Hom a b).d_deg h q f hf)
    (C.compL_mem _ _ _ B.degree hf (by omega) (by omega)))
    (C.compL_mem _ _ _ ((C.Hom a b).sgn_mem hf) A.degree (by omega) (by omega))

/-- A cleared change of chart on both ends intertwines the full
perturbed differential on every coupon (F 1734–1745, 2574–2576). -/
theorem exchange_d {a' b' : C.Obj} (A' : Twist a') (B' : Twist b')
    (u : (C.Hom a' a).V) (v : (C.Hom b b').V)
    (hu : differential A' A u = 0) (hv : differential B B' v = 0)
    (even : (C.Hom b b').sgn v = v) (f : (C.Hom a b).V) :
    differential A' B' (C.compL a' b b' v (C.compL a' a b f u)) =
      C.compL a' b b' v (C.compL a' a b (differential A B f) u) := by
  rw [differential_comp A' B B', differential_comp A' A B, hu, hv, even]
  simp

set_option maxHeartbeats 1200000 in
-- The tensor Hom comparison unfolds the perturbed complexes at three separate objects.
/-- At common port potential the perturbed disk has a dg category on the
original objects, with the original matrix compositions. This permits the
same disk to be used for both module actions and the cyclic trace
(F 1628–1634, 2564–2574). -/
def category (T : ∀ a : C.Obj, Twist a)
    (same : ∀ a b f, C.compL a b b (curvature (T b)) f = C.compL a a b f (curvature (T a))) :
    DGCat k where
  Obj := C.Obj
  Hom a b := homComplex (T a) (T b) (same a b)
  comp a b c :=
    { f := (C.comp a b c).f
      deg_le := (C.comp a b c).deg_le
      comm := by
        apply TensorProduct.ext'
        intro g f
        change (C.comp a b c).f (_ + _) = differential (T a) (T c) (C.compL a b c g f)
        exact (map_add _ _ _).trans (differential_comp (T a) (T b) (T c) g f).symm }
  id := C.id
  id_deg := C.id_deg
  id_closed a := by
    change differential (T a) (T a) (C.id a) = 0
    simp [differential, C.id_closed, C.sgn_id, C.compL_id, C.id_compL]
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

end ExoticS4.SweepAlgebra.GradedPassage
