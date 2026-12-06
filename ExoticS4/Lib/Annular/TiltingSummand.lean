module

public import ExoticS4.Lib.Annular.GeometricCut
public import ExoticS4.Lib.Homological.FieldFormality

/-!
# Evaluating an unshifted summand of a cut power

Over a field, the power comparison gives a deformation retract onto the
ordinary tensor space. A degree-zero geometric splitting of a power acts
on this space by an ordinary idempotent. Its image computes the entire
derived coefficient at the summand (X 3962–3981, 4294–4298).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

set_option backward.isDefEq.respectTransparency false

open CategoryTheory DGCat GComplex

variable {k : Type} [Field k]

/-- A linear map as a bigraded chain map in bidegree zero. -/
def ordinaryMap {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) : Hom (ofModule (k := k) V) (ofModule W) where
  f := f
  comm := LinearMap.ext fun _ => map_zero f
  deg_le h q x hx := by
    by_cases h' : h = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h'
      exact mem_ofModule_deg_zero (k := k) W (f x)
    · change f x ∈ (ofModule (k := k) W).deg h q
      rw [eq_zero_of_mem_ofModule_deg V h' hx, map_zero]
      exact zero_mem _

section Summand

variable {A : GComplex k} {W : Type} [AddCommGroup W] [Module k W]
  (α : Hom A (ofModule W)) (β : Hom (ofModule W) A)
  (split : ∀ x, A.d x = 0 → ∃ t, β.f (α.f x) = x + A.d t)

include split in
private theorem fixed_cycle (x : A.V) (hx : A.d x = 0) : α.f (β.f (α.f x)) = α.f x := by
  obtain ⟨t, ht⟩ := split x hx
  rw [ht, map_add, α.comm_apply]
  exact add_zero _

include split in
/-- The ordinary endomorphism on the full power is idempotent on vectors. -/
theorem tiltingProjector_idempotent (w : W) :
    (α.f ∘ₗ β.f) ((α.f ∘ₗ β.f) w) = (α.f ∘ₗ β.f) w :=
  fixed_cycle α β split (β.f w) (β.map_closed (x := w) rfl)

/-- The evaluation lands in the actual image of the idempotent even on
nonclosed inputs, by projecting once more after evaluating. -/
def summandEvaluation : Hom A (ofModule (LinearMap.range (α.f ∘ₗ β.f))) :=
  (ordinaryMap (α.f ∘ₗ β.f).rangeRestrict).comp α

include split in
/-- The image of the ordinary idempotent is a model at the unshifted label. -/
theorem summandEvaluation_quasiIso : (summandEvaluation α β).QuasiIso := by
  let E := α.f ∘ₗ β.f
  let incl := β.comp (ordinaryMap (LinearMap.range E).subtype)
  apply (summandEvaluation α β).quasiIso_of_inverse incl
  · intro x hx
    change ∃ t, β.f (α.f (β.f (α.f x))) = x + A.d t
    rw [fixed_cycle α β split x hx]
    exact split x hx
  · rintro ⟨y, w, hw⟩ _
    refine ⟨0, Subtype.ext ?_⟩
    change E (E y) = y + 0
    have idem (z : W) : E (E z) = E z := tiltingProjector_idempotent α β split z
    change E w = y at hw
    rw [← hw, idem, idem, add_zero]

end Summand

section Cut

variable {P D : DGCat k} (F : DGFunctor P D) (support : PowerCutSupport P) (ρ : WeightZeroAction P)
  (p : P.Obj) (ff : ∀ b, (F.map b p).QuasiIso)

local notation "L" => ρ.coefficient support
local notation "K" => F.induceLeft L

/-- Co-Yoneda and the incoming Hom comparison yield an actual contraction
of the induced coefficient at a power onto its ordinary tensor space. -/
def cutPowerRetract : DeformationRetract ((K).obj (F.obj p)) (ofModule (ρ.space p)) :=
  let u := coyonedaUnit L p
  let b := barMapRight (F.coyonedaMap p) L
  have hu : u.QuasiIso := ⟨Function.LeftInverse.injective (coyonedaAug_mapH_unit L p),
    Function.RightInverse.surjective (coyonedaUnit_mapH_aug L p)⟩
  have hb := barMapRight_quasiIso (F.coyonedaMap p) L ff
  have h : (b.comp u).QuasiIso := by
    change Function.Bijective (b.comp u).mapH
    rw [show (b.comp u).mapH = b.mapH.comp u.mapH from LinearMap.ext (Hom.mapH_comp b u)]
    exact hb.comp hu
  DeformationRetract.ofQuasiIsoFromZero (b.comp u) h rfl

/-- Action of a closed degree-zero cut arrow on the coefficient complex. -/
def closedAction (N : D.LeftModule) {a b : D.Obj} (f : (D.Hom a b).V)
    (df : (D.Hom a b).d f = 0) (hf : f ∈ (D.Hom a b).deg 0 0) : Hom (N.obj a) (N.obj b) where
  f := N.actL a b f
  comm := LinearMap.ext fun x => by
    simpa [df, (D.Hom a b).sgn_deg 0 0 f hf] using (N.d_actL a b f x).symm
  deg_le h q _ hx := N.actL_mem _ _ hf hx (zero_add h) (zero_add q)

variable {a : D.Obj} (i : (D.Hom a (F.obj p)).V) (r : (D.Hom (F.obj p) a).V)
  (di : (D.Hom a (F.obj p)).d i = 0) (dr : (D.Hom (F.obj p) a).d r = 0)
  (hi : i ∈ (D.Hom a (F.obj p)).deg 0 0) (hr : r ∈ (D.Hom (F.obj p) a).deg 0 0)
  (ri : ∃ h, D.compL a (F.obj p) a r i = D.id a + (D.Hom a a).d h)

include ri in
/-- For a geometric label split off a cut power up to homotopy, construct the evaluation
and prove it is a quasi-isomorphism onto the ordinary projector image.
Identification of that image with the named irreducible is an ordinary
representation calculation (X 3966–3976). -/
theorem cutSummand_evaluation :
    let model := cutPowerRetract F support ρ p ff
    let α := model.project.comp (closedAction K i di hi)
    let β := (closedAction K r dr hr).comp model.embed
    (∀ w, (α.f ∘ₗ β.f) ((α.f ∘ₗ β.f) w) = (α.f ∘ₗ β.f) w) ∧
      (summandEvaluation α β).QuasiIso := by
  let model := cutPowerRetract F support ρ p ff
  let I := closedAction K i di hi
  let R := closedAction K r dr hr
  let α := model.project.comp I
  let β := R.comp model.embed
  have split (x) (hx : ((K).obj a).d x = 0) : ∃ t, β.f (α.f x) = x + ((K).obj a).d t := by
    obtain ⟨h, dh⟩ := ri
    refine ⟨(K).actL a a h x - R.f (model.homotopy (I.f x)), ?_⟩
    have eqn := congrArg R.f (model.contract (I.f x))
    have left : R.f (I.f x) = x + ((K).obj a).d ((K).actL a a h x) := by
      change (K).actL _ _ r ((K).actL _ _ i x) = _
      rw [(K).actL_actL, dh, map_add, LinearMap.add_apply, (K).id_actL,
        (K).d_actL, hx, map_zero, add_zero]
    simp only [I.map_closed hx, map_zero, add_zero, map_sub, left, R.comm_apply] at eqn
    change R.f (model.embed.f (model.project.f (I.f x))) = _
    rw [map_sub, eqn]
    abel
  exact ⟨tiltingProjector_idempotent α β split, summandEvaluation_quasiIso α β split⟩

end Cut

end ExoticS4.Annular
