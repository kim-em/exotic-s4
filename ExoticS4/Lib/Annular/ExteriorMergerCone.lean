module

public import ExoticS4.Lib.Annular.ExteriorConeReduction
public import ExoticS4.Lib.Homological.DGCat.BarProduct

/-!
# Both finite reductions for a single exterior substitution

F 354–368, 567–576. For a directed edge of the aperture diagram the
normalized replacement has two vertices and one suspended split chart.
Its comparison is with the independently specified joint complex. The
substitution itself may have kernel, as in the two-dot fold. Inserting
the merger edge contracts the comparison without inverting that fold.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ExteriorChart.Merger

open GComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [CommRing k] {A B : GComplex k} (fold : Hom A B)

/-- Boundary of the edge with the split chart first (F 354–368). -/
def boundary : Hom A (A.prod B) where
  f := LinearMap.id.prod (-fold.f)
  comm := LinearMap.ext fun a => Prod.ext rfl ((congrArg Neg.neg (fold.comm_apply a)).trans
    (B.d.map_neg _).symm)
  deg_le _ _ _ ha := ⟨ha, neg_mem (fold.map_mem_deg ha)⟩

/-- The suspended edge, the split vertex, and the joint vertex (F 354–368). -/
abbrev flag := cone (boundary fold)

theorem differential (x a : A.V) (b : B.V) :
    (flag fold).d (x, a, b) = (-A.d x, x + A.d a, -fold.f x + B.d b) :=
  (cone_d_apply _ _ _).trans rfl

/-- Evaluate the two vertices in the joint chart and include the joint
vertex back. The contraction places the split vertex on the merger edge.
It holds for all coefficients before taking cohomology (F 354–368, 567–576). -/
def retract : DeformationRetract (flag fold) B where
  project :=
    { f := (fold.f ∘ₗ LinearMap.fst k _ _ + LinearMap.snd k _ _) ∘ₗ LinearMap.snd k _ _
      comm := LinearMap.ext fun ⟨x, a, b⟩ => by
        change fold.f (x + A.d a) + (-fold.f x + B.d b) = B.d (fold.f a + b)
        rw [map_add, map_add, fold.comm_apply]
        abel
      deg_le _ _ _ h := add_mem (fold.map_mem_deg h.2.1) h.2.2 }
  embed := (coneIncl (boundary fold)).comp (Hom.inr A B)
  homotopy := (LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _).prod 0
  homotopy_deg {h q} {x} hx := ⟨by
    change x.2.1 ∈ A.deg (h - 1 + 1) q
    rw [sub_add_cancel]
    exact hx.2.1, zero_mem _⟩
  project_include b := by
    change fold.f 0 + b = b
    rw [map_zero, zero_add]
  contract := fun ⟨x, a, b⟩ => by
    change (flag fold).d (a, 0, 0) + (((flag fold).d (x, a, b)).2.1, (0 : A.V), (0 : B.V)) =
      (x, a, b) - ((0 : A.V), (0 : A.V), fold.f a + b)
    rw [differential, differential]
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, map_zero, add_zero, sub_zero,
      sub_add_cancel_right]
    exact congrArg (fun u => (u, a, -fold.f a)) (show -A.d a + (x + A.d a) = x by abel)

/-- Evaluate the entire flag in an independent bigraded Hom. The target can
be the Hom of the chosen face. Its two local disk maps and the homotopy
placing this particular substitution edge are sufficient (F 354–368).
All three summands, including the suspended input, are evaluated. -/
def realize {F : GComplex k} (split : Hom A F) (joint : Hom B F)
    (H : A.V →ₗ[k] F.V) (degree : ∀ {h q x}, x ∈ A.deg h q → H x ∈ F.deg (h - 1) q)
    (edge : ∀ x, F.d (H x) + H (A.d x) = split.f x - joint.f (fold.f x)) :
    Hom (flag fold) F where
  f := H ∘ₗ LinearMap.fst k _ _ +
    (split.f ∘ₗ LinearMap.fst k _ _ + joint.f ∘ₗ LinearMap.snd k _ _) ∘ₗ LinearMap.snd k _ _
  comm := LinearMap.ext fun ⟨x, a, b⟩ => by
    change H ((flag fold).d (x, a, b)).1 + (split.f ((flag fold).d (x, a, b)).2.1 +
      joint.f ((flag fold).d (x, a, b)).2.2) =
      F.d (H x + (split.f a + joint.f b))
    rw [differential]
    simp only [map_neg, map_add, split.comm_apply, joint.comm_apply]
    rw [eq_sub_of_add_eq (edge x)]
    abel
  deg_le h q z hz := by
    change H z.1 + (split.f z.2.1 + joint.f z.2.2) ∈ F.deg h q
    exact add_mem (by simpa only [add_sub_cancel_right] using degree (h := h + 1) hz.1)
      (add_mem (split.map_mem_deg hz.2.1) (joint.map_mem_deg hz.2.2))

/-- The cone of this flag-to-joint comparison contracts in one cut step,
on both an arbitrary source flag and an independently given target foam
(F 354–368, 569–576). -/
theorem finite_reductions (z : (flag fold).V) (b : B.V) :
    let r := retract fold
    let R := (cone r.project).cutRemainder (projectionStep r)
    R (z, 0) = 0 ∧ R (0, b) = 0 :=
  ⟨projection_remainder _ _, projection_remainder _ _⟩

/-- A collision at the split vertex whose coefficient folds to zero
bounds by the merger edge. Its boundary retains the differential of the
input, including for a nonclosed parameter chain (F 354–368, 498–505). -/
theorem collision_edge (a : A.V) (zero : fold.f a = 0) :
    (flag fold).d (a, 0, 0) + (A.d a, (0 : A.V), (0 : B.V)) = (0, a, 0) := by
  rw [differential]
  simp only [zero, neg_zero, map_zero, add_zero, neg_add_cancel, Prod.mk_add_mk]

end ExoticS4.Annular.ExteriorChart.Merger
