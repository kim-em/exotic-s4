module

public import ExoticS4.Lib.Annular.ShiftedEnvelope
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar

/-!
# Shifted Hom tests on summands of parallel powers

A splitting in bidegree-zero cohomology suffices. In each bidegree the
Hom between two summands is the image of the two power projectors acting
on the power Hom. Thus the power calculation gives the negative and
boundary tests for all translates (X 3945–3952, 3966–3976, 4214–4216).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}
local notation "H" => C.cohomologyCategory

/-- Splitting of a label off a power in the degree-preserving homotopy category. -/
structure PowerSummand (a p : C.Obj) where
  /-- Bidegree-zero class including the label into the power. -/
  incl : (C.Hom a p).H
  /-- Bidegree-zero class projecting the power onto the label. -/
  proj : (C.Hom p a).H
  incl_deg : incl ∈ (C.Hom a p).Hdeg 0 0
  proj_deg : proj ∈ (C.Hom p a).Hdeg 0 0
  split : (H).compL a p a proj incl = (H).id a

namespace PowerSummand

/-- The same chain-level witnesses that evaluate a tilting summand give
the two cohomology classes used to restrict its Hom spaces. -/
def ofHomotopy {a p : C.Obj} (i : (C.Hom a p).V) (r : (C.Hom p a).V)
    (di : (C.Hom a p).d i = 0) (dr : (C.Hom p a).d r = 0)
    (hi : i ∈ (C.Hom a p).deg 0 0) (hr : r ∈ (C.Hom p a).deg 0 0)
    (ri : ∃ h, C.compL a p a r i = C.id a + (C.Hom a a).d h) : PowerSummand a p where
  incl := (C.Hom a p).cls i di
  proj := (C.Hom p a).cls r dr
  incl_deg := (C.Hom a p).cls_mem_Hdeg di hi
  proj_deg := (C.Hom p a).cls_mem_Hdeg dr hr
  split := by
    obtain ⟨s, hs⟩ := ri
    have comp := (C.comp a p a).cohomologyTensor_cls dr di
    refine comp.trans ?_
    change (C.Hom a a).cls (C.compL a p a r i) _ = (C.Hom a a).cls (C.id a) _
    exact (C.Hom a a).cls_eq_of_sub_eq_d _ _ s (by rw [hs]; abel)

variable {a b p q : C.Obj} (A : PowerSummand a p) (B : PowerSummand b q) (h j : ℤ)

/-- Sandwich a label arrow between the projection from its source power and
the inclusion into its target power. -/
def toPowers : (C.Hom a b).Hdeg h j →ₗ[k] (C.Hom p q).Hdeg h j :=
  (((H).compL p b q B.incl).comp (((H).compL p a b).flip A.proj)).restrict fun _ hx =>
    (H).compL_mem _ _ _ B.incl_deg
      ((H).compL_mem _ _ _ hx A.proj_deg (add_zero h) (add_zero j)) (zero_add h) (zero_add j)

/-- Restrict an arbitrary power arrow to its two summands. -/
def fromPowers : (C.Hom p q).Hdeg h j →ₗ[k] (C.Hom a b).Hdeg h j :=
  (((H).compL a q b B.proj).comp (((H).compL a p q).flip A.incl)).restrict fun _ hx =>
    (H).compL_mem _ _ _ B.proj_deg
      ((H).compL_mem _ _ _ hx A.incl_deg (add_zero h) (add_zero j)) (zero_add h) (zero_add j)

theorem restrict_extend (f : (C.Hom a b).Hdeg h j) :
    fromPowers A B h j (toPowers A B h j f) = f := by
  apply Subtype.ext
  change (H).compL _ _ _ B.proj ((H).compL _ _ _
    ((H).compL _ _ _ B.incl ((H).compL _ _ _ f.val A.proj)) A.incl) = f.val
  rw [(H).compL_assoc, (H).compL_assoc, A.split, (H).compL_id,
    ← (H).compL_assoc, B.split, (H).id_compL]

/-- The two ordinary idempotents act on a power arrow by post- and
precomposition. Their simultaneous image is its label Hom. -/
def homCorner :
    (C.Hom a b).Hdeg h j ≃ₗ[k]
      LinearMap.range ((toPowers A B h j).comp (fromPowers A B h j)) :=
  let i := toPowers A B h j
  let r := fromPowers A B h j
  have e : LinearMap.range (i.comp r) = LinearMap.range i :=
    LinearMap.range_comp_of_range_eq_top i
      (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective
        (show Function.RightInverse i r from restrict_extend A B h j)))
  (LinearEquiv.ofInjective i (Function.LeftInverse.injective (restrict_extend A B h j))).trans
    (LinearEquiv.ofEq _ _ e.symm)

include A B in
/-- Vanishing passes to two homotopy summands in each individual bidegree. -/
theorem vanishes (hp : (C.Hom p q).Hdeg h j = ⊥) : (C.Hom a b).Hdeg h j = ⊥ := by
  have : Subsingleton ((C.Hom p q).Hdeg h j) := Submodule.subsingleton_iff_eq_bot.2 hp
  exact Submodule.subsingleton_iff_eq_bot.1
    ((show Function.LeftInverse _ _ from restrict_extend A B h j).injective.subsingleton)

include A B in
/-- After translating both summands the entire negative and the unequal-character
boundary tests reduce to the original power Homs (X 4214–4216). -/
theorem shifted_tests (bound : (C.Hom p q).CohGE 0)
    (edge : ∀ h j : ℤ, h + j = 0 → j ≠ 0 → (C.Hom p q).Hdeg h j = ⊥) (s t : ℤ) :
    (∀ n : ℤ, n < 0 → (C.evenShiftEnvelope.Hom (a, s) (b, t)).Hdeg n 0 = ⊥) ∧
      (s ≠ t → (C.evenShiftEnvelope.Hom (a, s) (b, t)).Hdeg 0 0 = ⊥) :=
  ⟨fun n hn => (C.evenShiftEnvelope_Hom a b s t n).trans
      (vanishes A B _ _ (GComplex.cohGE_iff.mp bound _ _ (by omega))),
    fun hst => (C.evenShiftEnvelope_Hom a b s t 0).trans
      (vanishes A B _ _ (edge _ _ (by omega) (by omega)))⟩

end PowerSummand
end ExoticS4.DGCat
