module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Strict.BarPushforward

/-!
# Intermediate objects inside a cuff aperture

Factor a strand coefficient through a small family of actual reduced foam
complexes, allowing all their Hom chains and all bar lengths.  The extra
degeneracy inserts the endpoint identity. In quantum degree four its
augmentation vanishes on the whole bar. This calculation is local to a
single aperture of F 354–368. The exterior may change between apertures in
the categorical coend of those lines.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.PantsCuffMovie.Factorizations

open DGCat Gl2 Tangle MatchingModel FoamCat.Reduced

variable {k : Type} [Field k]

/-- A string from `a` to `b` with both outside arrows retained, summed
over all intermediate objects and lengths (F 354–368, 569–576). -/
abbrev strings (C : DGCat k) (a b : C.Obj) : GComplex k :=
  barTensor (C.coyoneda b) (C.yoneda a)

section Projection

variable (C : DGCat k) (a b : C.Obj)

local notation "B" => strings C a b

/-- Homogeneous part of the endpoint extra degeneracy at a single bidegree
(F 354–368, 569–576). -/
def insertEndpoint (h q : ℤ) (x : (B).V) : (B).V :=
  (B).proj (h - 1, q) (yonedaK (C.coyoneda b) a x)

/-- The primitive has the same quantum degree even if the intermediate
objects have different shifts (F 354–368). -/
theorem insertEndpoint_mem (h q : ℤ) (x : (B).V) :
    insertEndpoint C a b h q x ∈ (B).deg (h - 1) q :=
  (B).proj_mem (h - 1, q) (yonedaK (C.coyoneda b) a x)

/-- When the endpoint Hom vanishes in a bidegree, the extra degeneracy
contracts the identity there, including its value on noncycles
(F 354–368, 569–576). -/
theorem insertEndpoint_boundary {h q : ℤ} {x : (B).V} (hx : x ∈ (B).deg h q)
    (zeroEnd : ∀ y ∈ (C.Hom a b).deg h q, y = 0) :
    (B).d (insertEndpoint C a b h q x) + insertEndpoint C a b (h + 1) q ((B).d x) = x :=
  have vanish := zeroEnd _ ((yonedaAug (C.coyoneda b) a).map_mem_deg hx)
  have raw := yonedaK_spec (C.coyoneda b) a x
  have eqn : (B).d (yonedaK (C.coyoneda b) a x) + yonedaK (C.coyoneda b) a ((B).d x) = x :=
    raw.trans (by rw [vanish, map_zero, sub_zero])
  by simp only [insertEndpoint, (B).d_proj_shift, sub_add_cancel, add_sub_cancel_right,
    ← map_add, eqn, (B).proj_of_mem (h, q) hx]

end Projection

section Transport

open TensorProduct

variable {C D : DGCat k} (F : DGFunctor C D) (a b : C.Obj)

/-- Apply a strict chart change to the entire string, including both
endpoint arrows and every intermediate complex (F 354–368, 498–505). -/
def push : GComplex.Hom (strings C a b) (strings D (F.obj a) (F.obj b)) :=
  F.pushBarTensor (F.coyonedaMap b) (F.yonedaMap a)

/-- The endpoint section is natural on chains, before the two
factorization bars are contracted (F 354–368, 569–576). -/
theorem push_unit (v : (C.Hom a b).V) :
    (push F a b).f ((yonedaUnit (C.coyoneda b) a).f v) =
      (yonedaUnit (D.coyoneda (F.obj b)) (F.obj a)).f ((F.map a b).f v) :=
  (F.pushBarTensor_incl (F.coyonedaMap b) (F.yonedaMap a) 0 _).trans
    ((congrArg (barLayerIncl _ _ 0) (F.pushBarLayer_gen (F.coyonedaMap b)
      (F.yonedaMap a) 0 a v (C.id a))).trans
        (congrArg (fun y => (barPair (D.coyoneda (F.obj b)) (D.yoneda (F.obj a))
          (F.obj a)).f (((F.map a b).f v) ⊗ₜ[k] y))
          (F.map_id a)))

/-- Explicit homotopy between the wordwise chart map and evaluation,
transport on the endpoint Hom, then insertion at length zero. No
full-faithfulness condition on intermediate objects is needed
(F 354–368, 498–505, 569–576). -/
theorem push_homotopy (x : (strings C a b).V) :
    let M := C.coyoneda b
    let N := D.coyoneda (F.obj b)
    let c := push F a b
    let H := c.f ∘ₗ yonedaK M a
    (strings D (F.obj a) (F.obj b)).d (H x) + H ((strings C a b).d x) =
      c.f x - (yonedaUnit N (F.obj a)).f ((F.map a b).f ((yonedaAug M a).f x)) :=
  (congrArg₂ (· + ·) ((push F a b).comm_apply _).symm rfl).trans
    (((push F a b).f.map_add _ _).symm.trans
      ((congrArg (push F a b).f (yonedaK_spec (C.coyoneda b) a x)).trans
        (((push F a b).f.map_sub _ _).trans
          (congrArg ((push F a b).f x - ·) (push_unit F a b _)))))

/-- A strict change of chart is a quasi-isomorphism on these strings
exactly when it is one on the two endpoints. It may add intermediate
tangles with entirely different Hom complexes (F 354–368, 569–576). -/
theorem push_quasiIso_iff : (push F a b).QuasiIso ↔ (F.map a b).QuasiIso :=
  let u := yonedaUnit (C.coyoneda b) a
  let v := yonedaUnit (D.coyoneda (F.obj b)) (F.obj a)
  have eqn : (push F a b).mapH ∘ u.mapH = v.mapH ∘ (F.map a b).mapH :=
    funext fun x => (GComplex.Hom.mapH_comp _ _ x).symm.trans
      ((GComplex.Hom.mapH_congr (ψ := v.comp (F.map a b)) (push_unit F a b) x).trans
        (GComplex.Hom.mapH_comp _ _ x))
  have hu := yonedaUnit_quasiIso (C.coyoneda b) a
  have hv := yonedaUnit_quasiIso (D.coyoneda (F.obj b)) (F.obj a)
  (Function.Bijective.of_comp_iff _ hu).symm.trans
    ((iff_of_eq (congrArg Function.Bijective eqn)).trans (Function.Bijective.of_comp_iff' hv _))

end Transport

variable {R : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

include hT in
/-- The two-foot strand and the empty matching have no quantum-four
endomorphisms in any homological degree (F 1206–1231). -/
theorem matching_four {m : ℕ} (small : m ≤ 1) (r a : Matching m) (h : ℤ)
    (x : (homComplex (matchingCx P (Matching.toArc P k r a))
      (matchingCx P (Matching.toArc P k r a))).V)
    (hx : x ∈ (homComplex (matchingCx P (Matching.toArc P k r a))
      (matchingCx P (Matching.toArc P k r a))).deg h 4) : x = 0 :=
  let arc := Matching.toArc P k r a
  have dim : Module.finrank k (Arc₀.homDeg hT arc arc 4) = 0 :=
    (Matching.finrank_homDeg_toArc a a P k hT r 4).trans
      ((congrArg (fun c => arcRank m c 4) a.circleCount_self).trans
        (by interval_cases m <;> decide))
  have bottom : Arc₀.homDeg hT arc arc 4 = ⊥ := Submodule.finrank_eq_zero.mp dim
  have mem := (homMap P hT arc arc).map_mem_deg hx
  have z : (homEquiv P hT arc arc) x ∈ (⊥ : Submodule k _) := by
    simpa only [Arc₀.homComplex, bottom, ite_self, homMap, LinearEquiv.coe_toLinearMap] using mem
  (homEquiv P hT arc arc).map_eq_zero_iff.mp ((Submodule.mem_bot k).mp z)

/-- Adjoin a marked endpoint to any small family of foam complexes with
the same feet. Intermediate objects carry their original differentials
and all reduced morphisms (F 354–368, 1191–1200). -/
abbrev aperture {m : ℕ} (r a : Matching m) {J : Type}
    (W : J → Cx (FoamCat P k (Matching.Evens m))) : DGCat k :=
  dgCatOn (fun j : Option J => j.elim (matchingCx P (Matching.toArc P k r a)) W)

include hT in
/-- The whole quantum-four factorization bar in any one of the three U08
seam charts contracts. Every bar length and every intermediate complex
in the chosen family is allowed (F 354–368, 427–438). -/
theorem aperture_four {m : ℕ} (small : m ≤ 1) (r a : Matching m) {J : Type}
    (W : J → Cx (FoamCat P k (Matching.Evens m))) (h : ℤ)
    (x : (strings (aperture r a W) none none).V)
    (hx : x ∈ (strings (aperture r a W) none none).deg h 4) :
    let C := aperture r a W
    let B := strings C none none
    B.d (insertEndpoint C none none h 4 x) +
      insertEndpoint C none none (h + 1) 4 (B.d x) = x :=
  insertEndpoint_boundary _ _ _ hx (matching_four hT small r a h)

end ExoticS4.PantsCuffMovie.Factorizations
