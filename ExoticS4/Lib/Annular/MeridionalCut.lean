module

public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop

/-!
# The meridional cut of the solid torus

Closing the longitudinal interval in a disk times an interval identifies its two
meridional boundary sides pointwise (F l.263–266; X l.1752–1756, 4406–4408). The cut
and closure below are inverse on closed supports with matched boundary sides. The formulas
also apply to the supports of collared tangles and commute with changing the
transverse placement. A separate longitudinal degree computation uses oriented
parametrizations to retain the sign of each traversal.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set TauCeti
open scoped unitInterval

/-- The transverse disk in the standard solid torus. -/
abbrev Disk := Metric.closedBall (0 : ℂ) 1

/-- The solid torus, with the cut at longitudinal coordinate `1`. -/
abbrev SolidTorus := Circle × Disk

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two boundary sides of a meridional cut, ordered along the positive longitude. -/
def bank (b : Bool) : I := if b then 1 else 0

/-- Both boundary sides map to the same meridional mark. -/
@[simp] theorem unitToCircle_bank (b : Bool) : unitToCircle (bank b) = 1 := by
  cases b <;> simp [bank]

/-- The geometric closure map. The transverse coordinate is unchanged. -/
def close : C(I × X, Circle × X) where
  toFun p := (unitToCircle p.1, p.2)
  continuous_toFun := unitToCircle.continuous.comp continuous_fst |>.prodMk continuous_snd

/-- Every point admits a cut representative. -/
theorem close_surjective : Function.Surjective (close (X := X)) := by
  rintro ⟨z, x⟩
  obtain ⟨t, rfl⟩ := unitToCircle_surjective z
  exact ⟨(t, x), rfl⟩

/-- The product slab gives the quotient topology of the sewn solid torus
(F l.263–266). -/
theorem close_isQuotientMap [CompactSpace X] [T2Space X] :
    Topology.IsQuotientMap (close (X := X)) :=
  close.continuous.isClosedMap.isQuotientMap close.continuous close_surjective

/-- The two points above a marked transverse point are precisely its two boundary sides
(F l.263–266; X l.1752–1756). -/
theorem close_eq_iff {p q : I × X} :
    close p = close q ↔ p.2 = q.2 ∧
      (p.1 = q.1 ∨ (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) := by
  constructor
  · intro h
    exact ⟨congrArg (Prod.snd : Circle × X → X) h, eq_or_of_unitToCircle_eq (congrArg Prod.fst h)⟩
  · rintro ⟨hx, ht | ⟨hp, hq⟩ | ⟨hp, hq⟩⟩
    · exact Prod.ext (congrArg unitToCircle ht) hx
    · exact Prod.ext (by simp only [close, ContinuousMap.coe_mk, hp, hq,
        unitToCircle_zero, unitToCircle_one]) hx
    · exact Prod.ext (by simp only [close, ContinuousMap.coe_mk, hp, hq,
        unitToCircle_zero, unitToCircle_one]) hx

/-- Compatibility of a support with pointwise sewing at the two boundary sides. -/
def MatchedBanks (S : Set (I × X)) : Prop :=
  ∀ x : X, ((0 : I), x) ∈ S ↔ ((1 : I), x) ∈ S

/-- A cut taken by pullback has matching boundary sides. -/
theorem matchedBanks_preimage (L : Set (Circle × X)) : MatchedBanks (close ⁻¹' L) := by
  intro x
  simp [close]

/-- Resealing and then cutting recovers precisely the original support when the
boundary sides match (F l.263–266). -/
theorem preimage_image_close {S : Set (I × X)} (hS : MatchedBanks S) :
    close ⁻¹' (close '' S) = S := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro p ⟨q, hq, he⟩
  rcases close_eq_iff.mp he with ⟨hx, ht | ⟨hq₀, hp₁⟩ | ⟨hq₁, hp₀⟩⟩
  · exact (Prod.ext ht hx) ▸ hq
  · rcases p with ⟨pt, px⟩
    rcases q with ⟨qt, qx⟩
    simp only at hx hq₀ hp₁
    subst qt pt qx
    exact (hS px).mp hq
  · rcases p with ⟨pt, px⟩
    rcases q with ⟨qt, qx⟩
    simp only at hx hq₁ hp₀
    subst qt pt qx
    exact (hS px).mpr hq

/-- Cutting and resealing recovers the original support of the link. -/
theorem image_preimage_close (L : Set (Circle × X)) : close '' (close ⁻¹' L) = L :=
  close_surjective.image_preimage L

/-- Cutting and resealing are inverse for closed supports with matched boundary sides.
For the disk this applies inside the compact meridional slab (F l.263–266). -/
def closedSupportEquiv [CompactSpace X] [T2Space X] :
    {L : Set (Circle × X) // IsClosed L} ≃
      {S : Set (I × X) // IsClosed S ∧ MatchedBanks S} where
  toFun L := ⟨close ⁻¹' L.val, L.property.preimage close.continuous,
    matchedBanks_preimage L.val⟩
  invFun S := ⟨close '' S.val, close.continuous.isClosedMap _ S.property.1⟩
  left_inv L := Subtype.ext (image_preimage_close L.val)
  right_inv S := Subtype.ext (preimage_image_close S.property.2)

/-- Transverse placement commutes with pointwise sewing of the cut supports
(F l.235–236, 263–266; X l.1742–1743). -/
theorem close_image_placement (e : X → Y) (S : Set (I × X)) :
    close '' (Prod.map id e '' S) = Prod.map id e '' (close '' S) := by
  rw [image_image, image_image]
  rfl

/-- Pulling back at the cut commutes with transverse placement. Every lift of
a placed point keeps its original longitudinal coordinate (F l.235–236). -/
theorem preimage_close_placement (e : X → Y) (L : Set (Circle × X)) :
    close ⁻¹' (Prod.map id e '' L) = Prod.map id e '' (close ⁻¹' L) := by
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨z, x⟩, hx, he⟩
    have hz : z = unitToCircle t := congrArg Prod.fst he
    have hy : e x = y := congrArg (Prod.snd : Circle × Y → Y) he
    exact ⟨(t, x), show (unitToCircle t, x) ∈ L from hz ▸ hx, Prod.ext rfl hy⟩
  · rintro ⟨⟨s, x⟩, hx, he⟩
    have ht : s = t := congrArg Prod.fst he
    subst s
    have hy : e x = y := congrArg (Prod.snd : I × Y → Y) he
    exact ⟨(unitToCircle t, x), hx, Prod.ext rfl hy⟩

/-- Sew an arc at its two boundary sides, keeping its transverse endpoint coordinates
(X l.1752–1756). -/
def sewArc {b b' : Bool} {x x' : X}
    (a : Path (bank b, x) (bank b', x')) : Path ((1 : Circle), x) (1, x') :=
  (a.map close.continuous).cast
    (Prod.ext (unitToCircle_bank b).symm rfl) (Prod.ext (unitToCircle_bank b').symm rfl)

/-- The longitude of a sewn arc is a based circle loop. -/
def longitude {b b' : Bool} {x x' : X}
    (a : Path (bank b, x) (bank b', x')) : Path (1 : Circle) 1 :=
  (sewArc a).map continuous_fst

/-- A front-to-back arc contributes `+1`, a back-to-front arc `-1`,
and a same-side arc contributes zero. This is the degree of the actual
longitudinal loop, including when the arc backtracks inside the slab
(X l.1744–1748, 1765, 3863–3866). -/
theorem longitude_degree {b b' : Bool} {x x' : X}
    (a : Path (bank b, x) (bank b', x')) :
    Circle.degree (longitude a) = (if b' then 1 else 0) - (if b then 1 else 0) := by
  have h := Circle.sub_eq_degree_mul (longitude a)
    (θ := fun t => (2 * Real.pi) * ((a t).1 : ℝ)) (by fun_prop)
    (fun t => (unitToCircle_apply (a t).1).symm)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbank (s : Bool) : (bank s : ℝ) = ((if s then 1 else 0 : ℤ) : ℝ) := by
    cases s <;> simp [bank]
  simp only [a.source, a.target, hbank] at h
  apply Int.cast_injective (α := ℝ) (mul_right_cancel₀ hp.ne' ?_)
  rw [Int.cast_sub]
  linear_combination -h

/-- Sewing paths commutes with a continuous transverse placement, with both
endpoints at their placed meridional points (F l.235–236, 263–266). -/
theorem sewArc_placement {b b' : Bool} {x x' : X}
    (e : C(X, Y)) (a : Path (bank b, x) (bank b', x')) :
    sewArc (b := b) (b' := b') (a.map (f := Prod.map id e)
      (continuous_fst.prodMk (e.continuous.comp continuous_snd))) =
      (sewArc a).map (f := Prod.map id e)
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)) :=
  Path.ext (funext fun _ => rfl)

/-- Successive arcs of an oriented component cut at a marked disk. At each
join the transverse endpoints agree after sewing (F l.263–266). -/
inductive ArcWalk (X : Type*) [TopologicalSpace X] : X → X → Type _
  | nil (x : X) : ArcWalk X x x
  | cons {x y z : X} {b b' : Bool} (a : Path (bank b, x) (bank b', y)) :
      ArcWalk X y z → ArcWalk X x z

namespace ArcWalk

/-- Concatenate the geometrically sewn arcs in traversal order. -/
def sew {x y : X} (w : ArcWalk X x y) : Path ((1 : Circle), x) (1, y) :=
  match w with
  | .nil x => Path.refl (1, x)
  | .cons a rest => (sewArc a).trans rest.sew

/-- Sum of the signed boundary-side traversals of an oriented component
(X l.1744–1748, 3863–3866). -/
def signedCrossing {x y : X} (w : ArcWalk X x y) : ℤ :=
  match w with
  | .nil _ => 0
  | .cons (b := b) (b' := b') _ rest =>
      ((if b' then 1 else 0) - (if b then 1 else 0)) + rest.signedCrossing

/-- The winding of a sewn component is the sum of its signed cut traversals.
The formula includes arbitrary cut length and works for closed walks with
backtracking (F l.263–266; X l.1752–1765). -/
theorem degree_sew {x y : X} (w : ArcWalk X x y) :
    Circle.degree (w.sew.map continuous_fst) = w.signedCrossing := by
  induction w with
  | nil x => exact Circle.degree_refl 1
  | cons a rest ih =>
    rw [sew, Path.map_trans, Circle.degree_trans]
    change Circle.degree (longitude a) + _ = _
    rw [longitude_degree, ih]
    rfl

/-- Transverse placement of all arcs in a cut component (F l.235–236). -/
def place (e : C(X, Y)) {x y : X} (w : ArcWalk X x y) : ArcWalk Y (e x) (e y) :=
  match w with
  | .nil x => .nil (e x)
  | .cons (b := b) (b' := b') a rest =>
      .cons (b := b) (b' := b') (a.map (f := Prod.map id e)
        (continuous_fst.prodMk (e.continuous.comp continuous_snd))) (rest.place e)

/-- The signed count on an oriented component is unchanged by transverse
placement (X l.1742–1748). -/
theorem signedCrossing_place (e : C(X, Y)) {x y : X} (w : ArcWalk X x y) :
    (w.place e).signedCrossing = w.signedCrossing := by
  induction w with
  | nil _ => rfl
  | cons a rest ih => simp only [place, signedCrossing, ih]

/-- Transverse placement before cutting has the same sewn path as placing each
parametrized arc (F l.235–236, 263–266). -/
theorem sew_place (e : C(X, Y)) {x y : X} (w : ArcWalk X x y) :
    (w.place e).sew = w.sew.map (f := Prod.map id e)
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)) := by
  induction w with
  | nil _ => rfl
  | cons a rest ih => rw [place, sew, sewArc_placement, ih, sew, Path.map_trans]

/-- Two parametrizations of a closed component along the meridional cut carry the same
signed count whenever their sewn components are freely homotopic
(X l.1765, 3863–3866). -/
theorem signedCrossing_eq_of_homotopy {x y : X} (w : ArcWalk X x x) (v : ArcWalk X y y)
    (F : C(I × I, Circle × X))
    (h₀ : ∀ t, F (0, t) = w.sew t) (h₁ : ∀ t, F (1, t) = v.sew t)
    (hF : ∀ s, F (s, 0) = F (s, 1)) :
    w.signedCrossing = v.signedCrossing := by
  rw [← w.degree_sew, ← v.degree_sew]
  exact Circle.degree_eq_of_homotopy _ _ (ContinuousMap.fst.comp F)
    (fun t => congrArg Prod.fst (h₀ t)) (fun t => congrArg Prod.fst (h₁ t))
    (fun s => congrArg Prod.fst (hF s))

end ArcWalk

/-- The product interval joining a placed core's two boundary sides, with the orientation
prescribed by its sign (X l.1748, 1752–1756). -/
def coreInterval (x : X) (positive : Bool) :
    Path (bank (!positive), x) (bank positive, x) :=
  if h : positive then
    (⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1).prod (Path.refl x)
      |>.cast (by simp [h, bank]) (by simp [h, bank])
  else
    (⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1).symm.prod (Path.refl x)
      |>.cast (by simp [h, bank]) (by simp [h, bank])

/-- Closing the placed product interval has a specified orientation and
constant transverse coordinate (X l.1748, 1814). -/
theorem sewArc_coreInterval (x : X) (positive : Bool) :
    sewArc (coreInterval x positive) =
      (if positive then Circle.expLoop else Circle.expLoop.symm).prod (Path.refl x) := by
  apply Path.ext
  funext t
  cases positive
  · change (unitToCircle (σ t), x) = (Circle.expLoop (σ t), x)
    rw [unitToCircle_apply, Circle.expLoop_apply]
  · change (unitToCircle t, x) = (Circle.expLoop t, x)
    rw [unitToCircle_apply, Circle.expLoop_apply]

/-- Moving a product core by transverse placement carries its oriented
sewn parametrization to the placed core (X l.1742–1748). -/
theorem sewArc_coreInterval_placement (e : C(X, Y)) (x : X) (positive : Bool) :
    (sewArc (coreInterval x positive)).map (f := Prod.map id e)
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)) =
      sewArc (coreInterval (e x) positive) := by
  rw [sewArc_coreInterval, sewArc_coreInterval]
  exact Path.ext (funext fun _ => rfl)

/-- The positive and negative product intervals have opposite geometric
degrees after closing (X l.3863–3866). -/
theorem coreInterval_degree (x : X) (positive : Bool) :
    Circle.degree (longitude (coreInterval x positive)) = if positive then 1 else -1 := by
  cases positive <;> simp [longitude_degree]

/-- Forgetting the orientation of a single core identifies its positive and
negative parametrizations as supports (X l.1748, 3863–3866). -/
theorem range_sewArc_coreInterval (x : X) (positive : Bool) :
    range (sewArc (coreInterval x positive)) = univ ×ˢ {x} := by
  rw [sewArc_coreInterval]
  have hpos : Function.Surjective Circle.expLoop := fun z => by
    obtain ⟨t, ht⟩ := unitToCircle_surjective z
    exact ⟨t, (Circle.expLoop_apply t).trans ((unitToCircle_apply t).symm.trans ht)⟩
  have hsurj : Function.Surjective
      (⇑(if positive then Circle.expLoop else Circle.expLoop.symm)) := by
    rw [← Set.range_eq_univ] at hpos ⊢
    cases positive <;> simpa only [Bool.false_eq_true, ↓reduceIte, Path.symm_range]
  ext ⟨z, y⟩
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨mem_univ _, (congrArg (Prod.snd : Circle × X → X) ht).symm⟩
  · rintro ⟨_, hy⟩
    obtain ⟨t, ht⟩ := hsurj z
    exact ⟨t, Prod.ext ht (show x = y from hy.symm)⟩

end ExoticS4.Annular.MeridionalCut
