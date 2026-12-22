module

public import ExoticS4.Paper.Manifold.ProductBarThetaCorners
import all ExoticS4.External.DiffTopCurveRounding
import all ExoticS4.Paper.Manifold.ProductBarThetaCorners
import all ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all ExoticS4.Paper.Manifold.ProductBarThetaBand
import all ExoticS4.Paper.Manifold.ProductBarCore
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Rounding the theta cuff relative to the self collars

The longitude product detects the tangent along a bank. The height detects it
along a side, including where that side passes between the two sheets. At each
corner the other bank and side have compact ranges disjoint from the vertex,
so only the two straightened arcs enter the rounding disk (X l.1619–1624).
-/

public noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

/-- The two banks and two sides, each oriented in its original interval
parameter (X l.1620–1623). -/
def cuffArc (i : Bool × Bool) : C(I, RoundedBoundary) :=
  if i.1 then (bankPath i.2).toContinuousMap else (sidePath i.2).toContinuousMap

/-- Each original closed arc is embedded (X l.1620–1623). -/
theorem cuffArc_isEmbedding (i : Bool × Bool) : IsEmbedding (cuffArc i) := by
  rcases i with ⟨b, r⟩
  cases b
  · exact ((sidePath r).continuous.isClosedEmbedding (side_injective r)).isEmbedding
  · exact ((bankPath r).continuous.isClosedEmbedding (bankPath_injective r)).isEmbedding

/-- The endpoints of all four arcs are among the four marked corners (X l.1620–1623). -/
theorem cuffArc_ends (i : Bool × Bool) :
    cuffArc i 0 ∈ range (fun p : Bool × Bool => corner p.1 p.2) ∧
      cuffArc i 1 ∈ range (fun p : Bool × Bool => corner p.1 p.2) := by
  rcases i with ⟨b, r⟩
  cases b
  · exact ⟨⟨(true, r), rfl⟩, ⟨(false, r), rfl⟩⟩
  · exact ⟨⟨(r, true), (bankPath r).source.symm⟩, ⟨(r, false), (bankPath r).target.symm⟩⟩

/-- The four arcs cover exactly the parametrized outer cuff (X l.1620–1623). -/
theorem cuffArc_cover : range outerCuff = ⋃ i, range (cuffArc i) := by
  rw [outerCuff_range, ← range_bankPath true, ← range_bankPath false]
  ext q
  change ((q ∈ range (bankPath true) ∨ q ∈ range (sidePath false)) ∨
    q ∈ range (bankPath false)) ∨ q ∈ range (sidePath true) ↔ _
  rw [mem_iUnion]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨(true, true), h⟩
    · exact ⟨(false, false), h⟩
    · exact ⟨(true, false), h⟩
    · exact ⟨(false, true), h⟩
  · rintro ⟨⟨b, r⟩, h⟩
    cases b <;> cases r
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inl h))

private abbrev edgeOpen := External.DiffTop.edgeInterior

private def edgeParam (x : edgeOpen) : I := ⟨x.val, x.property.1.le, x.property.2.le⟩

private theorem bank_smooth (u : Bool) : ContMDiff (𝓡 1) (𝓡 2) ∞ (bank u) := by
  apply (roundedBoundary_contMDiff_iff_ambient _).mpr
  let v := parallel ⟨if u then 3/5 else -(3/5), by cases u <;> norm_num⟩
  let f (z : Circle) := z * offset u
  have hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f := contMDiff_id.mul contMDiff_const
  have ht : ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun z : Circle => (if u then (1:ℝ) else -1) * Real.sqrt (3/2 + (f z : ℂ).re + (v : ℂ).re)) :=
    contMDiff_const.mul (((contMDiff_const.add (realPart_contMDiff.comp hf)).add
      contMDiff_const).sqrt (fun z => (show 0 < 3/2 + (f z : ℂ).re + (v : ℂ).re by
        linarith [re_ge_neg_one (f z), parallel_re ⟨if u then 3/5 else -(3/5), by cases u <;> norm_num⟩]).ne'))
  have hv : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : Circle => v) := contMDiff_const
  cases u
  · exact (hv.prodMk hf).prodMk ht
  · exact (hf.prodMk hv).prodMk ht

private theorem side_smooth (r : Bool) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun t : edgeOpen => sidePath r (edgeParam t)) := by
  apply (roundedBoundary_contMDiff_iff_ambient _).mpr
  let s := edge r
  let T (t : edgeOpen) := height (s, edgeParam t)
  let C (t : edgeOpen) := cosine (s, edgeParam t)
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ T := by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : edgeOpen =>
      (1 - x.val) * footHeight true s - x.val * footHeight false s)
    have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : edgeOpen => x.val) := contMDiff_subtypeVal
    exact ((contMDiff_const.sub hv).mul contMDiff_const).sub (hv.mul contMDiff_const)
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ C := by
    change ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x => (T x ^ 2 - 3/2) / (2 * (phase s : ℂ).re))
    exact ((ht.pow 2).sub contMDiff_const).div_const _
  have hsq (t : edgeOpen) : 1 - (C t)^2 ≠ 0 := by
    have h := cosine_bounds (s, edgeParam t)
    have hp := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)
    change 1 - cosine (s, edgeParam t)^2 ≠ 0
    nlinarith
  have him := ((contMDiff_const.sub (hc.pow 2)).sqrt hsq).neg
  have hd : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (fun t : edgeOpen => direction (s, edgeParam t)) := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    apply ContMDiff.codRestrict_sphere
    exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hc.prodMk_space him)
  have hp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (fun _ : edgeOpen => phase s) := contMDiff_const
  exact ((hp.mul hd).prodMk (hp.mul hd.inv)).prodMk ht

private def between (a b : ℝ) (hab : a ≠ b) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun t := (1-t)*a + t*b
  invFun y := (y-a)/(b-a)
  left_inv t := by field_simp [sub_ne_zero.mpr hab.symm]; ring
  right_inv y := by field_simp [sub_ne_zero.mpr hab.symm]; ring
  contMDiff_toFun := ((contMDiff_const.sub contMDiff_id).mul contMDiff_const).add
    (contMDiff_id.mul contMDiff_const)
  contMDiff_invFun := (contMDiff_id.sub contMDiff_const).div_const _

private theorem bank_angles_differ : alpha ≠ 2 * Real.pi - alpha := by
  linarith [alpha_bounds.2, Real.pi_pos]

private theorem arc_smooth (i : Bool × Bool) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun t : edgeOpen => cuffArc i (edgeParam t)) := by
  rcases i with ⟨b, r⟩
  cases b
  · exact side_smooth r
  · exact (bank_smooth r).comp (contMDiff_circleExp.comp
      ((between _ _ bank_angles_differ).contMDiff.comp contMDiff_subtypeVal))

private theorem ambient_incl_smooth :
    ContMDiff (𝓡 2) ambientModel ∞ (fun q : RoundedBoundary => q.val.val) :=
  (roundedBoundary_contMDiff_iff_ambient id).mp contMDiff_id

private def productPhase (q : RoundedBoundary) := q.val.val.1.1 * q.val.val.1.2

private theorem productPhase_smooth : ContMDiff (𝓡 2) (𝓡 1) ∞ productPhase :=
  ambient_incl_smooth.fst.fst.mul ambient_incl_smooth.fst.snd

private theorem arc_immersive (i : Bool × Bool) (t : edgeOpen) :
    Function.Injective (mfderiv 𝓘(ℝ) (𝓡 2) (fun x : edgeOpen => cuffArc i (edgeParam x)) t) := by
  have ht : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ Subtype.val t :=
    TauCeti.isLocalDiffeomorph_subtype_val t
  have hf := (arc_smooth i).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) (x := t)
  rcases i with ⟨b, r⟩
  cases b
  · let f (x : edgeOpen) := cuffArc (false, r) (edgeParam x)
    let T (q : RoundedBoundary) := q.val.val.2
    have hn : footHeight true (edge r) ≠ -(footHeight false (edge r)) :=
      ne_of_gt (by linarith [footHeight_pos true (edge r), footHeight_pos false (edge r)])
    let B := between _ _ hn
    have he : T ∘ f = B ∘ Subtype.val := by
      funext x
      change (1 - x.val) * footHeight true (edge r) - x.val * footHeight false (edge r) =
        (1 - x.val) * footHeight true (edge r) + x.val * (-footHeight false (edge r))
      ring
    have hi := ((ht.comp 𝓘(ℝ) ℝ (B.isLocalDiffeomorph _)).isInvertible_mfderiv
      (by simp)).bijective.injective
    rw [← he, mfderiv_comp t (ambient_incl_smooth.snd.mdifferentiableAt (by simp)) hf] at hi
    exact Function.Injective.of_comp hi
  · let f (x : edgeOpen) := cuffArc (true, r) (edgeParam x)
    let B := between _ _ bank_angles_differ
    have he : productPhase ∘ f = Circle.exp ∘ (B ∘ Subtype.val) := by
      funext x
      exact ((congrArg Prod.fst (cornerCoordinates_eq r _)).symm.trans
        (congrArg Prod.fst (bank_coordinates r _)))
    have hi := (((ht.comp 𝓘(ℝ) ℝ (B.isLocalDiffeomorph _)).comp (𝓡 1) Circle
      (TauCeti.isLocalDiffeomorphAt_circleExp _)).isInvertible_mfderiv
        (by simp)).bijective.injective
    rw [← he, mfderiv_comp t (productPhase_smooth.mdifferentiableAt (by simp)) hf] at hi
    exact Function.Injective.of_comp hi

private theorem corner_on_bank (u r : Bool) : corner u r ∈ range (bankPath u) := by
  cases r
  · exact ⟨1, (bankPath u).target⟩
  · exact ⟨0, (bankPath u).source⟩

private theorem corner_cross (u r : Bool) :
    ∀ᶠ q in 𝓝[range outerCuff] (corner u r),
      (cornerCoordinates u q).1 = (cornerCoordinates u (corner u r)).1 ∨
        (cornerCoordinates u q).2 = (cornerCoordinates u (corner u r)).2 := by
  let K := range (bankPath (!u)) ∪ range (sidePath (!r))
  have hclosed : IsClosed K := ((isCompact_range (bankPath (!u)).continuous).union
    (isCompact_range (sidePath (!r)).continuous)).isClosed
  have hnot : corner u r ∉ K := by
    rintro (h | ⟨t, ht⟩)
    · cases u
      · exact disjoint_left.mp disjoint_banks h (corner_on_bank false r)
      · exact disjoint_left.mp disjoint_banks (corner_on_bank true r) h
    · have he := congrArg (fun p : Width × I => p.1.val) (point_injective ht)
      cases r <;> norm_num [edge] at he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot)] with q hq hk
  rw [cuffArc_cover, mem_iUnion] at hq
  obtain ⟨⟨b, s⟩, t, rfl⟩ := hq
  cases b
  · by_cases he : s = r
    · subst s; exact Or.inl (side_coordinates u r t)
    · have hs : s = !r := by cases s <;> cases r <;> simp_all
      subst s; exact (hk (Or.inr ⟨t, rfl⟩)).elim
  · by_cases he : s = u
    · subst s
      obtain ⟨v, hv⟩ := corner_on_bank u r
      exact Or.inr ((congrArg Prod.snd (bank_coordinates u _)).trans
        (hv ▸ (congrArg Prod.snd (bank_coordinates u (Circle.exp (longAngle v)))).symm))
    · have hs : s = !u := by cases s <;> cases u <;> simp_all
      subst s; exact (hk (Or.inl ⟨t, rfl⟩)).elim


/-- A regularly parametrized smooth outer cuff. During the rounding its image agrees
with the four original arcs outside the corner neighborhoods, including on both
original self collars of positive width (X l.1619–1624). -/
theorem exists_smooth_outerCuff :
    ∃ (δ : Bool → ℝ) (U : Bool × Bool → Opens RoundedBoundary) (d : C(Circle, RoundedBoundary)),
      (∀ b, 0 < δ b) ∧ (∀ p, corner p.1 p.2 ∈ U p) ∧
      (Pairwise fun p q => Disjoint (U p : Set RoundedBoundary) (U q)) ∧
      (∀ p b, Disjoint (U p : Set RoundedBoundary) (closedSelfCollar b (δ b))) ∧
      IsEmbedding d ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z)) ∧
      ∃ H : outerCuff.Homotopy d, ∀ t : I, IsEmbedding (fun z => H (t, z)) ∧
        range (fun z => H (t, z)) \ (⋃ p, (U p : Set RoundedBoundary)) =
          range outerCuff \ (⋃ p, (U p : Set RoundedBoundary)) ∧
        ∀ b, Disjoint (range (fun z => H (t, z))) (closedSelfCollar b (δ b)) := by
  obtain ⟨δ, U, hδ, hU, hdisj, hcollar⟩ := exists_corner_neighborhoods
  obtain ⟨d, hd⟩ := ExoticS4.External.DiffTop.exists_round_fourCornerCircle
    outerCuff outerCuff_isEmbedding (fun p => corner p.1 p.2) corner_injective
    (by rintro _ ⟨p, rfl⟩; exact corner_mem_outer _ _) cuffArc cuffArc_isEmbedding
    cuffArc_cover cuffArc_ends arc_smooth arc_immersive
    (fun p => ⟨_, cornerCoordinates_local p.1 p.2, corner_cross p.1 p.2⟩) U hU hdisj
  obtain ⟨ε, hε, havoid⟩ := exists_protectedCollars
  let w (b : Bool) := min (δ b) (ε b)
  have mono (b : Bool) {s a : ℝ} (h : s ≤ a) : closedSelfCollar b s ⊆ closedSelfCollar b a :=
    image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg h) h))
  have hrel (p : Bool × Bool) (b : Bool) : Disjoint (U p : Set RoundedBoundary)
      (closedSelfCollar b (w b)) := (hcollar p b).mono_right (mono b (min_le_left _ _))
  obtain ⟨hemb, hreg, himm, H, hH⟩ := hd
  refine ⟨w, U, d, fun b => lt_min (hδ b) (hε b), hU, hdisj, hrel, hemb, hreg, himm, H, fun t =>
    ⟨(hH t).1, (hH t).2, fun b => disjoint_left.mpr ?_⟩⟩
  intro q hq hc
  have ho : q ∉ ⋃ p, (U p : Set RoundedBoundary) := by
    rintro hu
    obtain ⟨p, hp⟩ := mem_iUnion.mp hu
    exact disjoint_left.mp (hrel p b) hp hc
  have he : q ∈ range (fun z => H (t, z)) \ (⋃ p, (U p : Set RoundedBoundary)) := ⟨hq, ho⟩
  rw [(hH t).2] at he
  exact disjoint_left.mp (havoid b) he.1 (mono b (min_le_right _ _) hc)

end ExoticS4.KnotBar.ProductBar.ThetaBand
