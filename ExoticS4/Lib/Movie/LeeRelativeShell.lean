module

public import ExoticS4.Lib.Movie.LeeIsotopy
public import ExoticS4.Lib.Movie.LeeRoundedCore

/-!
# Relative transport across a spherical graft seam

A spherical shell motion fixes a neighbourhood of the input ball and the
outer unit sphere. The actual compact core and the actual graft therefore
use the same ambient motion, including the defining germ and labelled balls
(F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Set Filter Metric LeeFilling
open scoped Topology Manifold ContDiff

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- Every shell motion fixes a neighbourhood of the compact unit cutoff's boundary.
The terminal map preserves membership in the unit ball on both sides
(F l.1299–1306). -/
private theorem final_mem_unit_iff (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4)
    (fixed : ∀ x, 1 ≤ ‖x‖ → Φ.final x = x) (x : E4) :
    ‖Φ.final x‖ ≤ 1 ↔ ‖x‖ ≤ 1 :=
  ⟨fun h => le_of_not_gt fun hx => (not_le_of_gt hx) (fixed x hx.le ▸ h),
    fun h => le_of_not_gt fun hx => (not_le_of_gt hx)
      ((Φ.final.injective (fixed (Φ.final x) hx.le).symm) ▸ h)⟩

/-- Restrict the actual terminal ambient map to the compact unit cores
(F l.1299–1306). -/
theorem Isotopic.nonempty_coreHomeomorph (h : S.Isotopic T) :
    Nonempty (Core S.filling 1 ≃ₜ Core T.filling 1) := by
  obtain ⟨Φ, _, ⟨_, b, _, hb, fixed⟩, _, _, _, carrier, _⟩ := h
  let e := (Φ.final.toHomeomorph.image S.filling.surface.carrier).trans
    (Homeomorph.setCongr carrier.symm)
  exact ⟨e.subtype (fun x =>
    (final_mem_unit_iff Φ
      (fun y hy => (Φ.final_apply y).trans (fixed 1 y (.inr (hb.le.trans hy)))) x.val).symm)⟩

/-- Charts on a placed reference split determine the charts on the same
split after a collar-relative motion (F l.1299–1306). -/
def RoundedSplitCharts.transport (C : S.RoundedSplitCharts) (h : S.Isotopic T) :
    T.RoundedSplitCharts :=
  ofCoreHomeomorph (h.nonempty_coreHomeomorph.some.symm.trans C.coreHomeomorph)

private abbrev scaleInput : E4 ≃ₜ E4 := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)

private theorem radial_input_germ (S : SphericalCobordism source target) :
    S.filling.chart S.inputIndex =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] scaleInput :=
  S.input_chart

private theorem radial_input_image (S : SphericalCobordism source target) {A : Set E4}
    (hA : A ⊆ closedBall (0 : E4) 1) :
    S.filling.chart S.inputIndex '' A = scaleInput '' A :=
  image_congr fun _ hy => subset_of_mem_nhdsSet (radial_input_germ S) (hA hy)

private theorem radial_input_norm {x : E4} (hx : x ∈ closedBall (0 : E4) 1) :
    ‖scaleInput x‖ ≤ 1 / 2 := by
  change ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.mp hx)

private theorem eventually_in_chart {H : FramedLink → Type} (F : BallFilling H source)
    (hF : F.IsInUnitBall) (j : Fin F.n) {P : E4 → Prop}
    (hP : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), P y) :
    ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), P (F.chart j y) := by
  rw [eventually_nhdsSet_iff_forall]
  intro y hy
  obtain ⟨U, _, hU, _, hloc⟩ := F.isBallChart j
  have hc := (hloc y (hU hy)).1.contMDiffAt.continuousAt
  have hz := ball_subset_closedBall (hF.1 j (mem_image_of_mem _ hy))
  exact hc.eventually (eventually_nhdsSet_iff_forall.mp hP _ hz)

private theorem eventually_inner_germ (S : SphericalCobordism source target)
    {H : FramedLink → Type} {F : BallFilling H source} {D : BallFilling H target}
    {v : H source} {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (graft : (S.labelled v).IsSubstAlong S.inputIndex F D a) :
    ∀ᶠ x in 𝓝ˢ (scaleInput '' (F.surface.carrier ∩ closedBall (0 : E4) 1)),
      D.surface.f x = F.surface.f (scaleInput.symm x) := by
  rw [← scaleInput.isOpenMap.map_nhdsSet_eq scaleInput.continuous]
  change ∀ᶠ y in 𝓝ˢ (F.surface.carrier ∩ closedBall (0 : E4) 1),
    D.surface.f (scaleInput y) = F.surface.f (scaleInput.symm (scaleInput y))
  simp only [Homeomorph.symm_apply_apply]
  exact (graft.2.2.2.2.and ((radial_input_germ S).filter_mono
    (nhdsSet_mono inter_subset_right))).mono (fun _ hx => hx.2 ▸ hx.1)

private def graftIndex (S : SphericalCobordism source target) {m : ℕ} :
    ({j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin m) ≃ Fin m :=
  letI : IsEmpty {j : Fin S.filling.n // j ≠ S.inputIndex} :=
    ⟨fun j => j.property (Fin.ext (by have := S.one; omega))⟩
  Equiv.emptySum _ _

private theorem graftIndex_inr (S : SphericalCobordism source target) {m : ℕ} (j : Fin m) :
    graftIndex S (.inr j) = j := rfl

private theorem graftIndex_symm (S : SphericalCobordism source target) {m : ℕ} (j : Fin m) :
    (graftIndex S).symm j = .inr j := by
  apply (graftIndex S).injective
  exact (Equiv.apply_symm_apply _ _).trans (graftIndex_inr S j).symm

private theorem graftIndex_position (S : SphericalCobordism source target) {m : ℕ}
    (j : {i : Fin S.filling.n // i ≠ S.inputIndex} ⊕ Fin m) :
    (graftIndex S j).val = Filling.graftPosition S.inputIndex j := by
  cases j with
  | inl j => exact (j.property (Fin.ext (by have := S.one; omega))).elim
  | inr j =>
    rw [graftIndex_inr S j]
    simp [Filling.graftPosition, inputIndex]

/-- Two actual grafts of the same filling into collar-relative spherical
shells are isotopic. The index identification follows the inserted balls
through the two enumerations (F l.1294–1306, 1351–1354). -/
theorem Isotopic.graft {H : FramedLink → Type} {F : BallFilling H source}
    {D E : BallFilling H target} {v : H source}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    {b : Fin E.n ≃ {j : Fin T.filling.n // j ≠ T.inputIndex} ⊕ Fin F.n}
    (h : S.Isotopic T) (hF : F.IsInUnitBall)
    (left : (S.labelled v).IsSubstAlong S.inputIndex F D a)
    (right : (T.labelled v).IsSubstAlong T.inputIndex F E b) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4) (e : Fin D.n ≃ Fin E.n),
      D.IsotopicAlong E Φ e ∧ ∀ j : Fin F.n, e (a.symm (.inr j)) = b.symm (.inr j) := by
  obtain ⟨Φ, _, ⟨r, _, hr, _, fixed⟩, support, _, _, carrier, frame⟩ := h
  let e := (a.trans (graftIndex S)).trans (b.trans (graftIndex T)).symm
  let A := scaleInput '' (F.surface.carrier ∩ closedBall (0 : E4) 1)
  have inner : ∀ x ∈ A, ‖x‖ < r := fun _ ⟨_, hy, hxy⟩ =>
    hxy ▸ (radial_input_norm hy.2).trans_lt hr
  have nearInner : ∀ᶠ x in 𝓝ˢ A, ‖x‖ < r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhdsSet.mpr inner
  have fixedInner : ∀ᶠ x in 𝓝ˢ A, Φ.final x = x :=
    nearInner.mono fun x hx => (Φ.final_apply x).trans (fixed 1 x (.inl hx.le))
  have hl : D.surface.carrier = S.filling.surface.carrier ∪ A :=
    left.2.2.1.trans (congrArg (S.filling.surface.carrier ∪ ·)
      (radial_input_image S (inter_subset_right (s := F.surface.carrier))))
  have hR : E.surface.carrier = T.filling.surface.carrier ∪ A :=
    right.2.2.1.trans (congrArg (T.filling.surface.carrier ∪ ·)
      (radial_input_image T (inter_subset_right (s := F.surface.carrier))))
  have he (j : Fin F.n) : e (a.symm (.inr j)) = b.symm (.inr j) := by
    change b.symm ((graftIndex T).symm (graftIndex S (a (a.symm (.inr j))))) = _
    rw [Equiv.apply_symm_apply, graftIndex_inr, graftIndex_symm]
  refine ⟨Φ, e, ⟨support, ?_, ?_, ?_, ?_⟩, he⟩
  · intro i
    obtain ⟨j, rfl⟩ := (a.trans (graftIndex S)).symm.surjective i
    have hleft : (a.trans (graftIndex S)).symm j = a.symm (.inr j) :=
      congrArg a.symm (graftIndex_symm S j)
    rw [hleft, he]
    exact (right.2.1 j).1.trans (left.2.1 j).1.symm
  · intro i
    obtain ⟨j, rfl⟩ := (a.trans (graftIndex S)).symm.surjective i
    have hleft : (a.trans (graftIndex S)).symm j = a.symm (.inr j) :=
      congrArg a.symm (graftIndex_symm S j)
    rw [hleft, he]
    have stay : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), ‖scaleInput y‖ < r :=
      (isOpen_lt (continuous_norm.comp scaleInput.continuous) continuous_const).mem_nhdsSet.mpr
        (fun x hx => (radial_input_norm hx).trans_lt hr)
    filter_upwards [(left.2.1 j).2, (right.2.1 j).2,
      eventually_in_chart F hF j (radial_input_germ S),
      eventually_in_chart F hF j (radial_input_germ T),
      eventually_in_chart F hF j stay] with y hL hR hyL hyR hnear
    exact (hR.trans hyR).trans (((Φ.final_apply _).trans
      (fixed 1 _ (.inl hnear.le))).symm.trans (congrArg Φ.final (hL.trans hyL).symm))
  · have himage : Φ.final '' A = A :=
      (image_congr (g := id) (fun x hx => subset_of_mem_nhdsSet fixedInner hx)).trans (image_id A)
    rw [hl, hR, carrier, image_union, himage]
  · rw [hl, nhdsSet_union, eventually_sup]
    constructor
    · have eq : ∀ᶠ x in 𝓝ˢ T.filling.surface.carrier,
          E.surface.f x = T.filling.surface.f x := right.2.2.2.1
      rw [carrier] at eq
      change ∀ᶠ x in 𝓝ˢ (Φ.final.toHomeomorph '' S.filling.surface.carrier),
        E.surface.f x = T.filling.surface.f x at eq
      rw [← Φ.final.toHomeomorph.isOpenMap.map_nhdsSet_eq
        Φ.final.toHomeomorph.continuous] at eq
      change ∀ᶠ x in 𝓝ˢ S.filling.surface.carrier,
        E.surface.f (Φ.final x) = T.filling.surface.f (Φ.final x) at eq
      exact (eq.and (frame.and left.2.2.2.1)).mono fun x hx =>
        hx.1.trans (hx.2.1.trans hx.2.2.symm)
    · exact (fixedInner.and ((eventually_inner_germ S left).and
        (eventually_inner_germ T right))).mono fun x hx =>
        hx.1.symm ▸ (hx.2.2.trans hx.2.1.symm)

/-- Keeping both grafts in their substitution order gives the signed isotopy
with coefficient one, for any grading on the input labels
(F l.203–210, 1294–1306). -/
theorem Isotopic.ordered_graft {k : Type} [CommRing k] {H : FramedLink → Type}
    [∀ ℓ, AddCommGroup (H ℓ)] [∀ ℓ, Module k (H ℓ)]
    {F : BallFilling H source} {D E : BallFilling H target} {v : H source}
    (grade : ∀ ℓ, ℤ → Submodule k (H ℓ)) (h : S.Isotopic T) (hF : F.IsInUnitBall)
    (left : (S.labelled v).IsOrderedSubst S.inputIndex F D)
    (right : (T.labelled v).IsOrderedSubst T.inputIndex F E) :
    D.SignedIsotopy grade E 1 := by
  obtain ⟨a, ha, hs⟩ := left
  obtain ⟨b, hb, ht⟩ := right
  obtain ⟨Φ, e, motion, he⟩ := h.graft hF hs ht
  have samePosition (i : Fin D.n) : (graftIndex T (b (e i))) = graftIndex S (a i) := by
    obtain ⟨j, rfl⟩ := (a.trans (graftIndex S)).symm.surjective i
    have hleft : (a.trans (graftIndex S)).symm j = a.symm (.inr j) :=
      congrArg a.symm (graftIndex_symm S j)
    calc
      _ = graftIndex T (b (e (a.symm (.inr j)))) :=
        congrArg (fun i => graftIndex T (b (e i))) hleft
      _ = graftIndex T (b (b.symm (.inr j))) := congrArg (fun i => graftIndex T (b i)) (he j)
      _ = j := (congrArg (graftIndex T) (b.apply_symm_apply (.inr j))).trans (graftIndex_inr T j)
      _ = graftIndex S (a ((a.trans (graftIndex S)).symm j)) :=
        ((a.trans (graftIndex S)).apply_symm_apply j).symm
  refine .ordered motion (fun i j hij => hb.lt_iff_lt.mp ?_)
  change Filling.graftPosition T.inputIndex (b (e i)) <
    Filling.graftPosition T.inputIndex (b (e j))
  rw [← graftIndex_position T (b (e i)), ← graftIndex_position T (b (e j)),
    samePosition i, samePosition j, graftIndex_position S (a i), graftIndex_position S (a j)]
  exact ha hij

/-- Applying the orientation sum after the two relative grafts gives the
same coefficients at the fixed outgoing link (F l.1302–1306). -/
theorem Isotopic.evaluate_graft {F : BallFilling Label source}
    {D E : BallFilling Label target} {v : Label source}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    {b : Fin E.n ≃ {j : Fin T.filling.n // j ≠ T.inputIndex} ⊕ Fin F.n}
    (h : S.Isotopic T) (hF : F.IsInUnitBall)
    (left : (S.labelled v).IsSubstAlong S.inputIndex F D a)
    (right : (T.labelled v).IsSubstAlong T.inputIndex F E b) :
    evaluate D = evaluate E :=
  let ⟨_, _, motion, _⟩ := h.graft hF left right
  evaluate_isotopic motion

end ExoticS4.Movie.SphericalCobordism
