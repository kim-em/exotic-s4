module

public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Lib.Gluing.MarkedExcisionReading

/-!
# Finite cone reductions under a change of coefficient chart

F 561–576. Change the chain models on either side of an independently
specified comparison. The source projection and the target inclusion
have off-diagonal entries involving the chart homotopies. Keeping these
entries transfers the cut remainder on every chain of the comparison cone.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ExteriorChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open GComplex
variable {k : Type} [CommRing k] {A B A' B' : GComplex k}

/-- Remove the model summand before and after the contracting homotopy.
This leaves the same discrepancy and makes the homotopy zero on the
inclusion and after the projection (F 561–576). -/
def complement (r : DeformationRetract A A') : Hom A A where
  f := LinearMap.id - r.embed.f ∘ₗ r.project.f
  comm := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      r.embed.comm_apply, r.project.comm_apply]
  deg_le h q x hx := by
    change x - r.embed.f (r.project.f x) ∈ A.deg h q
    exact sub_mem hx (r.embed.map_mem_deg (r.project.map_mem_deg hx))

/-- Project the contracting homotopy to the complement at both ends (F 567–576). -/
def normal (r : DeformationRetract A A') :=
  (complement r).f ∘ₗ r.homotopy ∘ₗ (complement r).f

private theorem complement_apply (r : DeformationRetract A A') (x : A.V) :
    (complement r).f x = x - r.embed.f (r.project.f x) := rfl

private theorem project_complement (r : DeformationRetract A A') (x : A.V) :
    r.project.f ((complement r).f x) = 0 := by
  rw [complement_apply, map_sub, r.project_include, sub_self]

private theorem normal_contract (r : DeformationRetract A A') (x : A.V) :
    A.d (normal r x) + normal r (A.d x) = x - r.embed.f (r.project.f x) :=
  calc
    _ = (complement r).f (A.d (r.homotopy ((complement r).f x)) +
        r.homotopy (A.d ((complement r).f x))) := by
      simp only [normal, LinearMap.comp_apply, map_add, (complement r).comm_apply]
    _ = (complement r).f x := by
      rw [r.contract, project_complement, map_zero, sub_zero,
        complement_apply r ((complement r).f x),
        project_complement, map_zero, sub_zero]
    _ = _ := rfl

private theorem normal_deg (r : DeformationRetract A A') {h q : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) :
    normal r x ∈ A.deg (h - 1) q :=
  (complement r).map_mem_deg (r.homotopy_deg ((complement r).map_mem_deg hx))

variable (f : Hom A B)

/-- Reduce the source of the geometric comparison. Forgetting its homotopy
would drop the target component of the projection of a source word (F 569–576). -/
def sourceCone (r : DeformationRetract A A') :
    DeformationRetract (cone f) (cone (f.comp r.embed)) where
  project :=
    { f := (r.project.f ∘ₗ LinearMap.fst k _ _).prod
        (LinearMap.snd k _ _ + f.f ∘ₗ normal r ∘ₗ LinearMap.fst k _ _)
      comm := LinearMap.ext fun ⟨a, b⟩ => by
        change (r.project.f ((cone f).d (a, b)).1,
          ((cone f).d (a, b)).2 + f.f (normal r ((cone f).d (a, b)).1)) =
          (cone (f.comp r.embed)).d (r.project.f a, b + f.f (normal r a))
        rw [cone_d_apply, cone_d_apply]
        simp only [map_neg, map_add, r.project.comm_apply, ← f.comm_apply, Hom.comp,
          LinearMap.comp_apply, Prod.mk.injEq, true_and]
        have eqn := congrArg f.f (normal_contract r a)
        simp only [map_add, map_sub] at eqn
        rw [eq_sub_of_add_eq eqn]
        abel
      deg_le h q x hx := ⟨r.project.map_mem_deg hx.1, add_mem hx.2 (f.map_mem_deg
        (by simpa only [add_sub_cancel_right, LinearMap.comp_apply, LinearMap.fst_apply]
          using normal_deg r (h := h + 1) hx.1))⟩ }
  embed :=
    { f := LinearMap.prodMap r.embed.f LinearMap.id
      comm := LinearMap.ext fun ⟨a, b⟩ => by
        change (r.embed.f ((cone (f.comp r.embed)).d (a, b)).1,
          ((cone (f.comp r.embed)).d (a, b)).2) =
          (cone f).d (r.embed.f a, b)
        rw [cone_d_apply, cone_d_apply]
        simp only [map_neg, r.embed.comm_apply, Hom.comp, LinearMap.comp_apply]
      deg_le _ _ _ hx := ⟨r.embed.map_mem_deg hx.1, hx.2⟩ }
  homotopy := (-normal r ∘ₗ LinearMap.fst k _ _).prod 0
  homotopy_deg {h q x} hx := ⟨by
    change -(normal r x.1) ∈ A.deg (h - 1 + 1) q
    simpa only [add_sub_cancel_right, sub_add_cancel] using
      neg_mem (normal_deg r (h := h + 1) hx.1),
    zero_mem _⟩
  project_include := fun ⟨a, b⟩ => by
    change (r.project.f (r.embed.f a), b + f.f (normal r (r.embed.f a))) = (a, b)
    simp only [normal, LinearMap.comp_apply, complement_apply, r.project_include,
      sub_self, map_zero, add_zero]
  contract := fun ⟨a, b⟩ => by
    change (cone f).d (-(normal r a), 0) + (-(normal r ((cone f).d (a, b)).1), (0 : B.V)) =
      (a, b) - (r.embed.f (r.project.f a), b + f.f (normal r a))
    rw [cone_d_apply, cone_d_apply]
    simp only [map_zero, add_zero, map_neg, neg_neg, Prod.mk_add_mk,
      Prod.mk_sub_mk, normal_contract, sub_add_cancel_left]

/-- Reduce the target Hom of the independently given comparison. Including a
source chain in the old cone now adds its negative target homotopy (F 569–576). -/
def targetCone (r : DeformationRetract B B') :
    DeformationRetract (cone f) (cone (r.project.comp f)) where
  project :=
    { f := LinearMap.prodMap LinearMap.id r.project.f
      comm := LinearMap.ext fun ⟨a, b⟩ => by
        change (((cone f).d (a, b)).1, r.project.f ((cone f).d (a, b)).2) =
          (cone (r.project.comp f)).d (a, r.project.f b)
        rw [cone_d_apply, cone_d_apply]
        simp only [map_add, r.project.comm_apply, Hom.comp, LinearMap.comp_apply]
      deg_le _ _ _ hx := ⟨hx.1, r.project.map_mem_deg hx.2⟩ }
  embed :=
    { f := (LinearMap.fst k _ _).prod (r.embed.f ∘ₗ LinearMap.snd k _ _ -
        normal r ∘ₗ f.f ∘ₗ LinearMap.fst k _ _)
      comm := LinearMap.ext fun ⟨a, b⟩ => by
        change (((cone (r.project.comp f)).d (a, b)).1,
          r.embed.f ((cone (r.project.comp f)).d (a, b)).2 -
            normal r (f.f ((cone (r.project.comp f)).d (a, b)).1)) =
          (cone f).d (a, r.embed.f b - normal r (f.f a))
        rw [cone_d_apply, cone_d_apply]
        simp only [map_neg, map_add, map_sub, r.embed.comm_apply, f.comm_apply,
          Hom.comp, LinearMap.comp_apply, Prod.mk.injEq, true_and]
        rw [eq_sub_of_add_eq (normal_contract r (f.f a))]
        abel
      deg_le h q x hx := ⟨hx.1, sub_mem (r.embed.map_mem_deg hx.2)
        (by simpa only [add_sub_cancel_right, LinearMap.comp_apply, LinearMap.fst_apply]
          using normal_deg r (h := h + 1) (f.map_mem_deg hx.1))⟩ }
  homotopy := (0 : (cone f).V →ₗ[k] A.V).prod (normal r ∘ₗ LinearMap.snd k _ _)
  homotopy_deg hx := by exact ⟨zero_mem _, normal_deg r hx.2⟩
  project_include := fun ⟨a, b⟩ => by
    change (a, r.project.f (r.embed.f b - normal r (f.f a))) = (a, b)
    simp only [map_sub, r.project_include, normal, LinearMap.comp_apply,
      project_complement, sub_zero]
  contract := fun ⟨a, b⟩ => by
    change (cone f).d (0, normal r b) + ((0 : A.V), normal r ((cone f).d (a, b)).2) =
      (a, b) - (a, r.embed.f (r.project.f b) - normal r (f.f a))
    rw [cone_d_apply, cone_d_apply]
    simp only [map_zero, neg_zero, zero_add, map_add, Prod.mk_add_mk,
      Prod.mk_sub_mk, sub_self, Prod.mk.injEq, true_and]
    rw [eq_sub_of_add_eq (normal_contract r b)]
    abel

/-- Simultaneously reopen both sides of a proposed geometric cut using a
reverse chain map and the two homotopy operators (F 567–576). -/
def reopenStep (g : Hom B A) (H : Module.End k A.V) (J : Module.End k B.V) :
    Module.End k (cone f).V :=
  (-H ∘ₗ LinearMap.fst k _ _ + g.f ∘ₗ LinearMap.snd k _ _).prod
    (J ∘ₗ LinearMap.snd k _ _)

/-- The unmatched triangle term goes from the suspended source to the
target. No further triangle identity is needed for finite reduction
(F 567–576). Both homotopies are equations on arbitrary chains. -/
theorem reopen_remainder (g : Hom B A) (H : Module.End k A.V) (J : Module.End k B.V)
    (source : ∀ a, A.d (H a) + H (A.d a) = a - g.f (f.f a))
    (target : ∀ b, B.d (J b) + J (B.d b) = b - f.f (g.f b)) (a : A.V) (b : B.V) :
    (cone f).cutRemainder (reopenStep f g H J) (a, b) = (0, f.f (H a) - J (f.f a)) := by
  change (a, b) - ((cone f).d (-H a + g.f b, J b) +
    (-H ((cone f).d (a, b)).1 + g.f ((cone f).d (a, b)).2, J ((cone f).d (a, b)).2)) = _
  rw [cone_d_apply, cone_d_apply]
  simp only [map_add, map_neg, neg_add_rev, neg_neg, g.comm_apply, Prod.mk_add_mk, Prod.mk_sub_mk]
  rw [eq_sub_of_add_eq (source a), eq_sub_of_add_eq (target b)]
  exact Prod.ext (by abel_nf) (by abel_nf)

/-- One step kills every independent target generator. Two steps kill every
source word, even when it is not closed and its two triangle homotopies
differ (F 567–576). -/
theorem reopen_finite (g : Hom B A) (H : Module.End k A.V) (J : Module.End k B.V)
    (source : ∀ a, A.d (H a) + H (A.d a) = a - g.f (f.f a))
    (target : ∀ b, B.d (J b) + J (B.d b) = b - f.f (g.f b)) :
    let R := (cone f).cutRemainder (reopenStep f g H J)
    (∀ a, (R ^ 2) (a, 0) = 0) ∧ ∀ b, R (0, b) = 0 :=
  let eqn := reopen_remainder f g H J source target
  have right (b : B.V) := (eqn 0 b).trans (by simp only [map_zero, sub_zero, Prod.mk_zero_zero])
  ⟨fun a => by rw [sq, mul_apply_eq_comp, eqn a 0, right], right⟩

/-- Lift one step of a finite reduction together with the chart homotopy.
The remainder factors through the reduced chart (F 569–576). -/
def liftStep (r : DeformationRetract A A') (s : Module.End k A'.V) : Module.End k A.V :=
  r.homotopy + r.embed.f ∘ₗ s ∘ₗ r.project.f

theorem liftRemainder (r : DeformationRetract A A') (s : Module.End k A'.V) (x : A.V) :
    A.cutRemainder (liftStep r s) x = r.embed.f (A'.cutRemainder s (r.project.f x)) := by
  simp only [cutRemainder, liftStep, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.add_apply, LinearMap.comp_apply, map_add, ← r.embed.comm_apply, r.project.comm_apply,
    map_sub]
  rw [eq_sub_of_add_eq (r.contract x)]
  abel

/-- For a chart projection the reduced comparison is the identity. Its
cone sends the target coefficient back to the suspended source. Lifting
this operator gives a one-step reduction on both sides of the original
comparison, including all nonclosed foam inputs (F 561–576). -/
def projectionStep (r : DeformationRetract A A') : Module.End k (cone r.project).V :=
  liftStep (sourceCone r.project r) ((LinearMap.snd k A'.V A'.V).prod 0)

theorem projection_remainder (r : DeformationRetract A A') (x : (cone r.project).V) :
    (cone r.project).cutRemainder (projectionStep r) x = 0 :=
  let small := cone (r.project.comp r.embed)
  let s : Module.End k small.V := (LinearMap.snd k A'.V A'.V).prod 0
  have cancel (z : small.V) : small.cutRemainder s z = 0 := by
    obtain ⟨u, v⟩ := z
    change (u, v) - (small.d (v, 0) + ((small.d (u, v)).2, (0 : A'.V))) = 0
    rw [cone_d_apply, cone_d_apply]
    simp only [Hom.comp, LinearMap.comp_apply, r.project_include, map_zero, add_zero]
    exact Prod.ext (show u - (-A'.d v + (u + A'.d v)) = 0 by abel)
      (show v - (v + 0) = 0 by rw [add_zero, sub_self])
  (liftRemainder _ s x).trans ((congrArg _ (cancel _)).trans (map_zero _))

/-- Every positive power of the remainder carries the original embedding
and projection. The exponent can depend on the individual chain (F 569–576). -/
theorem liftRemainder_pow (r : DeformationRetract A A') (s : Module.End k A'.V) (x : A.V) :
    ∀ n : ℕ, (A.cutRemainder (liftStep r s) ^ (n + 1)) x =
      r.embed.f ((A'.cutRemainder s ^ (n + 1)) (r.project.f x))
  | 0 => by simpa only [zero_add, pow_one] using liftRemainder r s x
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp, liftRemainder_pow r s x n, liftRemainder, r.project_include,
      pow_succ' _ (n + 1), mul_apply_eq_comp]

/-- Local finite reduction on each of two independent spanning sets extends
to the whole cone, allowing different lengths on every generator (F 569–576). -/
theorem finite_on_cone (s : Module.End k (cone f).V)
    (S : Set A.V) (T : Set B.V) (hs : Submodule.span k S = ⊤) (ht : Submodule.span k T = ⊤)
    (left : ∀ a ∈ S, ∃ n : ℕ, ((cone f).cutRemainder s ^ n) (a, 0) = 0)
    (right : ∀ b ∈ T, ∃ n : ℕ, ((cone f).cutRemainder s ^ n) (0, b) = 0)
    (x : (cone f).V) : ∃ n : ℕ, ((cone f).cutRemainder s ^ n) x = 0 := by
  let R := (cone f).cutRemainder s
  let N := R.maxGenEigenspace 0
  have mem (v : (cone f).V) : v ∈ N ↔ ∃ n : ℕ, (R ^ n) v = 0 := by
    simpa only [zero_smul, sub_zero] using R.mem_maxGenEigenspace 0 v
  have l : Submodule.span k S ≤ N.comap (LinearMap.inl k A.V B.V) :=
    Submodule.span_le.mpr fun a ha => (mem _).mpr (left a ha)
  have t : Submodule.span k T ≤ N.comap (LinearMap.inr k A.V B.V) :=
    Submodule.span_le.mpr fun b hb => (mem _).mpr (right b hb)
  have hx := N.add_mem (l (hs.symm ▸ Submodule.mem_top (x := x.1)))
    (t (ht.symm ▸ Submodule.mem_top (x := x.2)))
  exact (mem x).mp (by simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk,
    zero_add, add_zero] using hx)

private theorem lift_finite (r : DeformationRetract A A') (s : Module.End k A'.V)
    (finite : ∀ y, ∃ n : ℕ, (A'.cutRemainder s ^ n) y = 0) (x : A.V) :
    ∃ n : ℕ, (A.cutRemainder (liftStep r s) ^ n) x = 0 :=
  let ⟨n, hn⟩ := finite (r.project.f x)
  ⟨n + 1, (liftRemainder_pow r s x n).trans (by rw [pow_succ', mul_apply_eq_comp, hn,
    map_zero, map_zero])⟩

/-- Transport both finite tests from the reduced comparison to the original
one. The target may be an independently supplied face Hom. The premise
requires cancellation on generators on each side of the reduced map (F 561–576). -/
theorem comparison_finite (a : DeformationRetract A A') (b : DeformationRetract B B')
    (s : Module.End k (cone (b.project.comp (f.comp a.embed))).V)
    (S : Set A'.V) (T : Set B'.V) (hs : Submodule.span k S = ⊤) (ht : Submodule.span k T = ⊤)
    (left : ∀ v ∈ S, ∃ n : ℕ,
      ((cone (b.project.comp (f.comp a.embed))).cutRemainder s ^ n) (v, 0) = 0)
    (right : ∀ v ∈ T, ∃ n : ℕ,
      ((cone (b.project.comp (f.comp a.embed))).cutRemainder s ^ n) (0, v) = 0) :
    let step := liftStep (sourceCone f a) (liftStep (targetCone (f.comp a.embed) b) s)
    ∀ x, ∃ n : ℕ, ((cone f).cutRemainder step ^ n) x = 0 :=
  lift_finite _ _ (lift_finite _ _ (finite_on_cone _ s S T hs ht left right))

end ExoticS4.Annular.ExteriorChart

namespace ExoticS4.MarkedBanks.Reading

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open DGCat Annular.ExteriorChart

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar} {banks : MarkedBanks k T C}
  {face : FaceTheory k o cut T} (r : banks.Reading face)
  (x y : (banks.bands.relTensor banks.negative banks.positive).Obj)

local notation "Cat₀" => banks.bands.relTensor banks.negative banks.positive
local notation "A" => DGCat.Hom Cat₀ x y
local notation "B" => face.C.Hom (r.functor.obj x) (r.functor.obj y)

/-- The inverse along the identity band and its two specified chain
homotopies give the actual two finite tests for the marked reading. The
target generators are those of the independently chosen face presentation
(F 567–576). -/
def reductionOfReopening (g : GComplex.Hom B A) (H : Module.End k (A).V) (J : Module.End k (B).V)
    (source : ∀ a, (A).d (H a) + H ((A).d a) = a - g.f ((r.functor.map x y).f a))
    (target : ∀ b, (B).d (J b) + J ((B).d b) = b - (r.functor.map x y).f (g.f b))
    (G : Set (B).V) (span : Submodule.span k G = ⊤) : r.Reduction x y where
  step := reopenStep (r.functor.map x y) g H J
  generators := G
  span := span
  source w := ⟨2, (reopen_finite _ g H J source target).1 w.chain⟩
  target v _ := ⟨1, by simpa only [pow_one] using (reopen_finite _ g H J source target).2 v⟩

end ExoticS4.MarkedBanks.Reading
