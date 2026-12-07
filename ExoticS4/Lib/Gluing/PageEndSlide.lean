module

public import ExoticS4.Lib.Gluing.IndependentPageHom
public import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-! # Sliding a Laurent coefficient on a marked cut Hom

F 2748–2756, 2770–2786. Lift the two end arrows in the marked excision
bar. At each length one needs primitives only for internal cycles. A power
may depend on the cycle and its length. The signed Laurent readings can
change both degrees, so the length argument uses total cohomology.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
local notation "B" => barTensor M L

/-- A length-preserving even operator with cyclewise primitives on the
internal layers acts locally nilpotently on the full bar, in arbitrary
Laurent order (F 2748–2756, 2772–2786). -/
theorem barEnd_of_layer_primitives (f : Module.End k (B).V) (len : PreservesLengthLinear M L f)
    (comm : ∀ x, f ((B).d x) = (B).d (f x))
    (primitive : ∀ n z, (barLayer M L n).d z = 0 →
      ∃ (j : ℕ) (u : (barLayer M L n).V), (barLayer M L n).d u = (barTopLinear M L f n ^ j) z)
    (ξ : (B).H) : ∃ j : ℕ, (mapTotalH f comm ^ j) ξ = 0 := by
  let F := mapTotalH f comm
  have iter (n : ℕ) {x : (B).V} (hx : x ∈ barLength M L n) (hz : (B).d x = 0) (j : ℕ) :
      ∃ (y : (B).V) (_ : y ∈ barLength M L n) (hy : (B).d y = 0),
        (F ^ j) ((B).cls x hz) = (B).cls y hy ∧
        (barTopLinear M L f n ^ j) (barLayerProj M L n x) = barLayerProj M L n y := by
    induction j with
    | zero => exact ⟨x, hx, hz, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨y, hl, hy, hF, ht⟩ := ih
      exact ⟨f y, len n y hl, map_closed_of_comm f comm hy,
        by rw [pow_succ', mul_apply_eq_comp, hF]; rfl,
        by rw [pow_succ', mul_apply_eq_comp, ht, barLayerProj_mapLinear M L f len n hl]⟩
  have lower (n : ℕ) (x : (B).H) (hx : x ∈ barLengthH M L n) :
      ∃ j : ℕ, (F ^ j) x ∈ barLengthBelowH M L n := by
    obtain ⟨⟨z, hz⟩, hl, rfl⟩ := hx
    obtain ⟨j, u, hu⟩ := primitive n _ (barLayerProj_closed M L n hl hz)
    obtain ⟨y, hlen, hy, hF, ht⟩ := iter n hl hz j
    exact ⟨j, hF.symm ▸ barClass_mem_below_of_top_zero M L n hlen hy
      ((cls_eq_zero_iff_exists _ _ _).mpr ⟨u, hu.trans ht⟩)⟩
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  induction n generalizing ξ with
  | zero =>
    obtain ⟨j, hj⟩ := lower 0 ξ hn
    exact ⟨j, by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using hj⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := lower (n + 1) ξ hn
    obtain ⟨i, hi⟩ := ih _ (by simpa only [barLengthBelowH_succ] using hj)
    exact ⟨i + j, by simpa only [pow_add, mul_apply_eq_comp] using hi⟩

end ExoticS4.DGCat

namespace ExoticS4.MarkedExcision.PageReading

open DGCat GComplex
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
  {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
  {s t : F.Link} (a : PageReading E s) (b : PageReading E t)

local notation "D" => E.bands.relTensor E.negative E.positive
local notation "M" =>
  E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative)
local notation "L" =>
  E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive)

/-- On the actual excision bar, compose with the indicated two marked
end cycles in opposite variances (F 2748–2754). -/
def cutEndDifference (u : (a.hom a).cocycles) (v : (b.hom b).cocycles) :
    Module.End k (a.hom b).V :=
  (D).compL a.obj b.obj b.obj v.val - ((D).compL a.obj a.obj b.obj).flip u.val

/-- The marked end difference commutes with the bar differential for an even target
cycle (F 2748–2754). -/
theorem cutEndDifference_comm (u : (a.hom a).cocycles) (v : (b.hom b).cocycles)
    (hv : (b.hom b).sgn v.val = v.val) (x : (a.hom b).V) :
    a.cutEndDifference b u v ((a.hom b).d x) = (a.hom b).d (a.cutEndDifference b u v x) := by
  have du : ((D).Hom a.obj a.obj).d u.val = 0 := u.property
  have dv : ((D).Hom b.obj b.obj).d v.val = 0 := v.property
  change _ = ((D).Hom a.obj b.obj).d (_ - _)
  simp only [cutEndDifference, LinearMap.sub_apply, LinearMap.flip_apply, map_sub,
    DGCat.d_compL, dv, du, hv, map_zero, LinearMap.zero_apply, zero_add, add_zero]

set_option maxHeartbeats 900000 in
-- Matching both marked compositions unfolds the relative tensor Hom and its two bar modules.
/-- The pointed excision identifies the two marked end classes in the whole
face Hom. Internal primitives for the actual bar compositions suffice for
their end comparison on every face morphism. For a simple-loop slide the
internal exponent is one. Disk filling permits a different exponent on
each closed internal chain (F 2748–2756, 2770–2786). -/
theorem faceEnd_of_cut_primitives (u : (a.hom a).cocycles) (v : (b.hom b).cocycles)
    (hv : (b.hom b).sgn v.val = v.val)
    (len : PreservesLengthLinear (M) (L) (a.cutEndDifference b u v))
    (primitive : ∀ n z, (barLayer (M) (L) n).d z = 0 →
      ∃ (j : ℕ) (p : (barLayer (M) (L) n).V),
        (barLayer (M) (L) n).d p = (barTopLinear (M) (L) (a.cutEndDifference b u v) n ^ j) z)
    (x : (F.C.Hom (F.obj s) (F.obj t)).H) :
    let U := a.toFaceH a ((a.hom a).cls u.val u.property)
    let V := b.toFaceH b ((b.hom b).cls v.val v.property)
    let δ : Module.End k (F.C.Hom (F.obj s) (F.obj t)).H :=
      (F.C.comp _ _ _).mapH₂ V - (F.C.comp _ _ _).mapH₂.flip U
    ∃ j : ℕ, (δ ^ j) x = 0 := by
  let f := a.cutEndDifference b u v
  let df := a.cutEndDifference_comm b u v hv
  let U := (a.hom a).cls u.val u.property
  let V := (b.hom b).cls v.val v.property
  let g := (F.C.comp _ _ _).mapH₂ (b.toFaceH b V) - (F.C.comp _ _ _).mapH₂.flip (a.toFaceH a U)
  have hs : Function.Semiconj (a.toFaceH b) (mapTotalH f df) g := by
    intro z
    obtain ⟨y, hy, rfl⟩ := exists_cls z
    let Z := (a.hom b).cls y hy
    have prod (i j l) (h : ((D).Hom j l).cocycles) (r : ((D).Hom i j).cocycles) :
        ((D).Hom i l).cls ((D).compL i j l h.val r.val)
          ((D).comp i j l |>.map_closed (tensor_closed h.property r.property)) =
        ((D).cohomologyCategory.comp i j l).f
          (((D).Hom j l).cls h.val h.property ⊗ₜ[k] ((D).Hom i j).cls r.val r.property) :=
      ((D).comp i j l).cohomologyTensor_cls h.property r.property |>.symm
    have hsub : mapTotalH f df Z =
        ((D).cohomologyCategory.comp a.obj b.obj b.obj).f (V ⊗ₜ[k] Z) -
        ((D).cohomologyCategory.comp a.obj a.obj b.obj).f (Z ⊗ₜ[k] U) :=
      ((Submodule.mkQ ((a.hom b).coboundaries.comap (a.hom b).cocycles.subtype)).map_sub
        ⟨_, ((D).comp _ _ _).map_closed (tensor_closed v.property hy)⟩
        ⟨_, ((D).comp _ _ _).map_closed (tensor_closed hy u.property)⟩).trans
        (congrArg₂ (· - ·) (prod _ _ _ v ⟨y, hy⟩) (prod _ _ _ ⟨y, hy⟩ u))
    change a.toFaceH b (mapTotalH f df Z) = g (a.toFaceH b Z)
    rw [hsub, map_sub, a.toFaceH_comp b b, a.toFaceH_comp a b]
    exact congrArg₂ (· - ·) ((F.C.comp _ _ _).cohomologyTensor_tmul _ _)
      ((F.C.comp _ _ _).cohomologyTensor_tmul _ _)
  obtain ⟨z, rfl⟩ := (a.toFaceH b).surjective x
  obtain ⟨j, hj⟩ := barEnd_of_layer_primitives (M) (L) f len df primitive z
  exact ⟨j, (show (g ^ j) (a.toFaceH b z) = a.toFaceH b ((mapTotalH f df ^ j) z) by
    simpa only [FunLike.coe_pow_eq_iterate] using ((hs.iterate_right j) z).symm).trans
      ((congrArg (a.toFaceH b) hj).trans (map_zero _))⟩

end ExoticS4.MarkedExcision.PageReading
