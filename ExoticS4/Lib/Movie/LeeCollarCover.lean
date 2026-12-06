module

public import ExoticS4.Lib.Movie.LeeGraftGeometry
public import ExoticS4.Lib.Movie.InputDefining
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Convex.Basic

/-!
# Open covers of collared Lee grafts

Thickening the actual seam on either side gives the open cover used for
Mayer–Vietoris (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Function Metric Filter Topology
open scoped unitInterval ContinuousMap

/-- Extend the contraction on an open collar by the identity off the other closed
piece. This compares the thickened piece with the original closed piece
(F l.1294–1306). -/
@[no_expose] private def collarExtension {X : Type} [TopologicalSpace X]
    {A B W : Set X} (hB : IsClosed B) (hW : IsOpen W) (hAB : A ∪ B = univ)
    (hseam : A ∩ B ⊆ W) (H : C(I × W, W))
    (hzero : ∀ x : W, (H (0, x)).val ∈ A)
    (hone : ∀ x : W, H (1, x) = x)
    (hfix : ∀ (t : I) (x : W), x.val ∈ A → H (t, x) = x) :
    ↥(Bᶜ ∪ W) ≃ₕ A := by
  classical
  let U := Bᶜ ∪ W
  have hAU : A ⊆ U := fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inr (hseam ⟨hx, hb⟩)
    · exact Or.inl hb
  have hBA (x : X) (hx : x ∉ B) : x ∈ A :=
    (show x ∈ A ∪ B from hAB ▸ mem_univ x).resolve_right hx
  let f : I × U → X := fun p =>
    if h : p.2.val ∈ W then (H (p.1, ⟨p.2.val, h⟩)).val else p.2.val
  let v : I × U → X := fun p => p.2.val
  have hv : Continuous v := continuous_subtypeVal.comp continuous_snd
  have hf : Continuous f := by
    rw [← continuousOn_univ]
    have hcover : v ⁻¹' Bᶜ ∪ v ⁻¹' W = univ :=
      eq_univ_of_forall fun p => p.2.property
    rw [← hcover, continuousOn_union_iff_of_isOpen (hB.isOpen_compl.preimage hv)
      (hW.preimage hv)]
    constructor
    · apply hv.continuousOn.congr
      intro p hp
      by_cases h : p.2.val ∈ W
      · exact (dite_eq_left h).trans (congrArg Subtype.val (hfix p.1 ⟨p.2.val, h⟩ (hBA _ hp)))
      · exact dite_eq_right h
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp (H.continuous.comp
        ((continuous_fst.comp continuous_subtypeVal).prodMk
          ((hv.comp continuous_subtypeVal).subtype_mk fun p => p.property)))).congr
        fun p => by
          change (H (p.val.1, ⟨p.val.2.val, p.property⟩)).val = f p.val
          simp [f, show p.val.2.val ∈ W from p.property]
  have fU (p : I × U) : f p ∈ U := by
    by_cases h : p.2.val ∈ W
    · simpa only [f, dite_eq_left h] using (show _ ∈ U from
        Or.inr (H (p.1, ⟨p.2.val, h⟩)).property)
    · simpa only [f, dite_eq_right h] using p.2.property
  have fA (x : U) : f (0, x) ∈ A := by
    by_cases h : x.val ∈ W
    · simpa only [f, dite_eq_left h] using hzero ⟨x.val, h⟩
    · simpa only [f, dite_eq_right h] using hBA _ (x.property.resolve_right h)
  have ffix (t : I) (x : U) (hx : x.val ∈ A) : f (t, x) = x.val := by
    by_cases h : x.val ∈ W
    · exact (dite_eq_left h).trans (congrArg Subtype.val (hfix t ⟨x.val, h⟩ hx))
    · exact dite_eq_right h
  have fone (x : U) : f (1, x) = x.val := by
    by_cases h : x.val ∈ W
    · exact (dite_eq_left h).trans (congrArg Subtype.val (hone ⟨x.val, h⟩))
    · exact dite_eq_right h
  exact {
    toFun := ⟨fun x => ⟨f (0, x), fA x⟩,
      (hf.comp (continuous_const.prodMk continuous_id)).subtype_mk fA⟩
    invFun := ⟨Set.inclusion hAU, continuous_inclusion hAU⟩
    left_inv := ⟨{
      toFun := fun p => ⟨f p, fU p⟩
      continuous_toFun := hf.subtype_mk fU
      map_zero_left := fun _ => rfl
      map_one_left := fun x => Subtype.ext (fone x) }⟩
    right_inv := ⟨{
      toContinuousMap := ContinuousMap.snd
      map_zero_left := fun x => Subtype.ext (ffix 0 (Set.inclusion hAU x) x.property).symm
      map_one_left := fun _ => rfl }⟩ }

private abbrev RadialBand (r R : ℝ) : Set E4 := {y | ‖y‖ ∈ Ioo r R}

private theorem norm_direction {y : E4} (hy : 0 < ‖y‖) :
    ‖‖y‖⁻¹ • y‖ = 1 := by
  simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le), hy.ne']

@[no_expose] private def radialProduct (K : FramedLink) {r R : ℝ} (hr : 0 ≤ r) :
    (linkSupport K × Ioo r R) ≃ₜ ↥(K.cone ∩ RadialBand r R) where
  toFun p :=
    have ht := hr.trans_lt p.2.property.1
    ⟨p.2.val • p.1.val, (K.smul_mem_cone _ ht _).mpr p.1.property.1,
      by simpa only [RadialBand, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ht.le,
        mem_sphere_zero_iff_norm.mp p.1.property.2, mul_one] using p.2.property⟩
  invFun y :=
    have hy := hr.trans_lt y.property.2.1
    (⟨‖y.val‖⁻¹ • y.val, (K.smul_mem_cone _ (inv_pos.mpr hy) _).mpr y.property.1,
      mem_sphere_zero_iff_norm.mpr (norm_direction hy)⟩, ⟨‖y.val‖, y.property.2⟩)
  left_inv p := by
    have ht := hr.trans_lt p.2.property.1
    have hn : ‖p.2.val • p.1.val‖ = p.2.val := by
      simp [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp p.1.property.2]
    exact Prod.ext (Subtype.ext (by simp [hn, smul_smul, ht.ne'])) (Subtype.ext hn)
  right_inv y := Subtype.ext (by simp [smul_smul, (hr.trans_lt y.property.2.1).ne'])
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).subtype_mk _
  continuous_invFun :=
    (((continuous_norm.comp continuous_subtypeVal).inv₀
      (fun y => (hr.trans_lt y.property.2.1).ne')).smul continuous_subtypeVal
      |>.subtype_mk _).prodMk ((continuous_norm.comp continuous_subtypeVal).subtype_mk _)

private theorem norm_radialProduct (K : FramedLink) {r R : ℝ} (hr : 0 ≤ r)
    (p : linkSupport K × Ioo r R) : ‖(radialProduct K hr p).val‖ = p.2.val := by
  simp [radialProduct, norm_smul, Real.norm_of_nonneg (hr.trans p.2.property.1.le),
    mem_sphere_zero_iff_norm.mp p.1.property.2]

private theorem radialBand_subset_thickening {δ : ℝ} (hr : 0 ≤ 1 - δ) :
    RadialBand (1 - δ) (1 + δ) ⊆ thickening δ (sphere (0 : E4) 1) := by
  intro y hy
  have hy₀ := hr.trans_lt hy.1
  let z := ‖y‖⁻¹ • y
  have hz : z ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr (norm_direction hy₀)
  have he : ‖y‖ • z = y := by simp [z, smul_smul, hy₀.ne']
  have hd : dist y z = |‖y‖ - 1| := by
    calc
      dist y z = ‖‖y‖ • z - (1 : ℝ) • z‖ := by rw [dist_eq_norm, he, one_smul]
      _ = |‖y‖ - 1| := by
        rw [← sub_smul, norm_smul, mem_sphere_zero_iff_norm.mp hz, mul_one, Real.norm_eq_abs]
  exact mem_thickening_iff.mpr ⟨z, hz, hd.symm ▸ abs_lt.mpr
    ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

private abbrev outerPiece (B : BallFilling H L) (D : BallFilling H L) :
    Set D.surface.carrier := Subtype.val ⁻¹' B.surface.carrier

private abbrev innerImage (B : BallFilling H L) (i : Fin B.n) (G : BallFilling H (B.link i)) :
    Set E4 := B.chart i '' (G.surface.carrier ∩ closedBall 0 1)

private abbrev innerPiece (B : BallFilling H L) (i : Fin B.n) (G : BallFilling H (B.link i))
    (D : BallFilling H L) : Set D.surface.carrier :=
  Subtype.val ⁻¹' innerImage B i G

/-- The actual graft has an open seam band. Its radial coordinate distinguishes
the two original closed pieces (F l.1294–1306). -/
private theorem exists_graftBand (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    ∃ (r R : ℝ) (_ : r < 1) (_ : 1 < R) (W : Set D.surface.carrier) (_ : IsOpen W)
      (e : (linkSupport (B.link i) × Ioo r R) ≃ₜ W),
      outerPiece B D ∩ innerPiece B i G D ⊆ W ∧
      (∀ p, (e p).val ∈ outerPiece B D ↔ 1 ≤ p.2.val) ∧
      (∀ p, (e p).val ∈ innerPiece B i G D ↔ p.2.val ≤ 1) := by
  obtain ⟨Φ, hΦ, heq⟩ := exists_inputPartialDiffeomorph (B.isBallChart i)
  let E := Φ.toOpenPartialHomeomorph
  obtain ⟨V, hV, hSV, hmodel⟩ := eventually_nhdsSet_iff_exists.mp (B.collar i)
  obtain ⟨δ, hδ, hband⟩ := (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open
    (hV.inter E.open_source) (fun y hy => ⟨hSV hy, hΦ (sphere_subset_closedBall hy)⟩)
  obtain ⟨g, hg, hcone⟩ := hG.2
  let ε := min δ ((1 - max 0 g) / 2)
  have hε : 0 < ε := lt_min hδ (by linarith [max_lt (show (0 : ℝ) < 1 by norm_num) hg])
  let r := 1 - ε
  let R := 1 + ε
  have hr : max 0 g ≤ r := by
    dsimp [r, ε]
    linarith [min_le_right δ ((1 - max 0 g) / 2), max_lt (show (0 : ℝ) < 1 by norm_num) hg]
  have hr₀ : 0 ≤ r := (le_max_left _ _).trans hr
  let T := RadialBand r R
  have hopen : IsOpen T := isOpen_Ioo.preimage continuous_norm
  have hTV : T ⊆ V ∩ E.source := fun y hy =>
    hband (thickening_mono (min_le_left _ _) _
      (radialBand_subset_thickening hr₀ hy))
  let A := outerPiece B D
  let J := innerPiece B i G D
  let P := (B.link i).cone ∩ T
  let W := (Subtype.val : D.surface.carrier → E4) ⁻¹' (E '' T)
  have houter (y : E4) (hy : y ∈ T) :
      E y ∈ B.surface.carrier ↔ y ∈ (B.link i).cone ∧ 1 ≤ ‖y‖ := by
    rw [show E y = B.chart i y from heq (hTV hy).2]
    by_cases h : 1 ≤ ‖y‖
    · simp only [h, and_true, (hmodel y (hTV hy).1).2 h]
    · exact iff_of_false (fun hx => Set.disjoint_left.mp B.isFramedSurface.disjoint hx
        (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.mpr (lt_of_not_ge h))⟩))
        (fun hx => h hx.2)
  have hinner (y : E4) (hy : y ∈ T) :
      E y ∈ innerImage B i G ↔ y ∈ (B.link i).cone ∧ ‖y‖ ≤ 1 := by
    constructor
    · rintro ⟨z, ⟨hz, hz₁⟩, hzy⟩
      have hzΦ : z ∈ E.source := hΦ hz₁
      have h : z = y := E.injOn hzΦ (hTV hy).2 ((heq hzΦ).trans hzy)
      subst z
      exact ⟨(hcone y ((le_max_right _ _).trans (hr.trans hy.1.le))).2.mp hz,
        mem_closedBall_zero_iff.mp hz₁⟩
    · rintro ⟨hc, h₁⟩
      exact ⟨y, ⟨(hcone y ((le_max_right _ _).trans (hr.trans hy.1.le))).2.mpr hc,
        mem_closedBall_zero_iff.mpr h₁⟩, (heq (hTV hy).2).symm⟩
  have hgraft (y : E4) (hy : y ∈ T) : E y ∈ D.surface.carrier ↔ y ∈ (B.link i).cone := by
    rw [graft.2.2.1, mem_union, houter y hy, hinner y hy, ← and_or_left]
    simp [le_total 1 ‖y‖]
  have himage : E '' P = D.surface.carrier ∩ E '' T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hgraft y hy.2).mpr hy.1, ⟨y, hy.2, rfl⟩⟩
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨(hgraft y hy).mp hx, hy⟩, rfl⟩
  let toImg : P ≃ₜ ↥(D.surface.carrier ∩ E '' T) :=
    E.homeomorphOfImageSubsetSource (inter_subset_right.trans fun _ hy => (hTV hy).2) himage
  let fromImg : ↥(D.surface.carrier ∩ E '' T) ≃ₜ W :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let e := (radialProduct (B.link i) hr₀).trans (toImg.trans fromImg)
  have hcoe (p : linkSupport (B.link i) × Ioo r R) :
      (e p).val.val = E (radialProduct (B.link i) hr₀ p).val := rfl
  refine ⟨r, R, by dsimp [r]; linarith, by dsimp [R]; linarith, W,
    (E.isOpen_image_of_subset_source hopen fun _ hy => (hTV hy).2).preimage
      continuous_subtypeVal, e, ?_, ?_, ?_⟩
  · intro x hx
    change x.val ∈ E '' T
    have h : x.val ∈ B.chart i '' linkSupport (B.link i) := graft_intersection hG ▸ hx
    obtain ⟨y, hy, hyx⟩ := h
    have hn := mem_sphere_zero_iff_norm.mp hy.2
    have hyT : y ∈ T := by
      change r < ‖y‖ ∧ ‖y‖ < R
      rw [hn]
      exact ⟨by dsimp [r]; linarith, by dsimp [R]; linarith⟩
    exact ⟨y, hyT, (heq (hTV hyT).2).trans hyx⟩
  · intro p
    let y := radialProduct (B.link i) hr₀ p
    change (e p).val.val ∈ B.surface.carrier ↔ _
    rw [hcoe, houter _ y.property.2, norm_radialProduct]
    exact and_iff_right y.property.1
  · intro p
    let y := radialProduct (B.link i) hr₀ p
    change (e p).val.val ∈ innerImage B i G ↔ _
    rw [hcoe, hinner _ y.property.2, norm_radialProduct]
    exact and_iff_right y.property.1

@[no_expose] private def bandHomotopy {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) : C(I × X, X) :=
  let f := fun p : I × X =>
    AffineMap.lineMap (q (e.symm p.2).2).val (e.symm p.2).2.val p.1.val
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply_module, smul_eq_mul]
    fun_prop
  ⟨fun p => e ((e.symm p.2).1, ⟨f p, (convex_Ioo r R).lineMap_mem
      (q (e.symm p.2).2).property (e.symm p.2).2.property p.1.property⟩),
    e.continuous.comp ((e.symm.continuous.comp continuous_snd).fst.prodMk
      (hf.subtype_mk _))⟩

private theorem bandHomotopy_zero {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) (x : X) :
    bandHomotopy e q (0, x) = e ((e.symm x).1, q (e.symm x).2) := by
  apply congrArg e
  exact Prod.ext rfl (Subtype.ext (by simp))

private theorem bandHomotopy_one {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) (x : X) :
    bandHomotopy e q (1, x) = x := by
  conv_rhs => rw [← e.apply_symm_apply x]
  apply congrArg e
  exact Prod.ext rfl (Subtype.ext (by simp))

private theorem bandHomotopy_fixed {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R))
    (t : I) (x : X) (hx : q (e.symm x).2 = (e.symm x).2) :
    bandHomotopy e q (t, x) = x := by
  conv_rhs => rw [← e.apply_symm_apply x]
  apply congrArg e
  refine Prod.ext rfl (Subtype.ext ?_)
  change AffineMap.lineMap (q (e.symm x).2).val (e.symm x).2.val t.val = (e.symm x).2.val
  simp [hx]

@[no_expose] private def bandOverlap {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (u : Ioo r R) : X ≃ₕ S where
  toFun := ⟨fun x => (e.symm x).1, e.symm.continuous.fst⟩
  invFun := ⟨fun z => e (z, u), e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  left_inv := ⟨{
    toContinuousMap := bandHomotopy e ⟨fun _ => u, continuous_const⟩
    map_zero_left := bandHomotopy_zero e _
    map_one_left := bandHomotopy_one e _ }⟩
  right_inv := by
    have heq :
        (⟨fun x => (e.symm x).1, e.symm.continuous.fst⟩ : C(X, S)).comp
          ⟨fun z => e (z, u), e.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
          ContinuousMap.id S := by
      ext z
      exact congrArg Prod.fst (e.symm_apply_apply (z, u))
    rw [heq]

private theorem closed_innerImage (B : BallFilling H L) (i : Fin B.n)
    (G : BallFilling H (B.link i)) : IsClosed (innerImage B i G) :=
  ((isCompact_closedBall (0 : E4) 1).inter_left G.isFramedSurface.isClosed |>.image_of_continuousOn
    ((B.isBallChart i).continuousOn.mono inter_subset_right)).isClosed

@[no_expose] private def innerCoreHomeomorph (hG : G.IsInUnitBall) :
    Core G (unitEndRadius hG).radius ≃ₜ innerImage B i G := by
  let f : Core G (unitEndRadius hG).radius → E4 := fun y => B.chart i y.val.val
  letI := compactSpace_core G (unitEndRadius hG).radius
  have hc : Continuous f := (B.isBallChart i).continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    fun y => mem_closedBall_zero_iff.mpr y.property
  have hj : Injective f := by
    obtain ⟨U, -, hU, hinj, -⟩ := B.isBallChart i
    exact fun x y h => Subtype.ext (Subtype.ext
      (hinj (hU (mem_closedBall_zero_iff.mpr x.property))
        (hU (mem_closedBall_zero_iff.mpr y.property)) h))
  have hr : range f = innerImage B i G := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.val, ⟨y.val.property, mem_closedBall_zero_iff.mpr y.property⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hball⟩, rfl⟩
      exact ⟨⟨⟨y, hy⟩, mem_closedBall_zero_iff.mp hball⟩, rfl⟩
  exact (hc.isClosedEmbedding hj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

/-- The actual graft carrier admits a Mayer–Vietoris cover whose pieces retract to
the original two cores and whose overlap retracts to the actual seam
(F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem exists_graft_openCover (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (b : EndRadius B) :
    ∃ (U V : Set D.surface.carrier), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (U ≃ₕ Core B b.radius) ∧
      Nonempty (V ≃ₕ Core G (unitEndRadius hG).radius) ∧
      Nonempty (↥(U ∩ V) ≃ₕ linkSupport (B.link i)) := by
  obtain ⟨r, R, hr, hR, W, hW, e, hseam, houter, hinner⟩ := exists_graftBand graft hG
  let A := outerPiece B D
  let J := innerPiece B i G D
  let U := Jᶜ ∪ W
  let V := Aᶜ ∪ W
  have hA : IsClosed A := B.isFramedSurface.isClosed.preimage continuous_subtypeVal
  have hJ : IsClosed J := (closed_innerImage B i G).preimage continuous_subtypeVal
  have hAJ : A ∪ J = univ := eq_univ_of_forall fun x =>
    show x.val ∈ B.surface.carrier ∪ innerImage B i G from graft.2.2.1 ▸ x.property
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases ha : x ∈ A
    · by_cases hj : x ∈ J
      · exact Or.inl (Or.inr (hseam ⟨ha, hj⟩))
      · exact Or.inl (Or.inl hj)
    · exact Or.inr (Or.inl ha)
  have hOverlap : U ∩ V = W := by
    ext x
    have hx : x ∈ A ∪ J := hAJ ▸ mem_univ x
    change ((x ∉ J ∨ x ∈ W) ∧ (x ∉ A ∨ x ∈ W)) ↔ x ∈ W
    change x ∈ A ∨ x ∈ J at hx
    tauto
  let qA : C(Ioo r R, Ioo r R) := ⟨fun u => ⟨max 1 u.val,
    lt_max_of_lt_left hr, max_lt hR u.property.2⟩,
    (continuous_const.max continuous_subtypeVal).subtype_mk _⟩
  let qJ : C(Ioo r R, Ioo r R) := ⟨fun u => ⟨min 1 u.val,
    lt_min hr u.property.1, min_lt_of_left_lt hR⟩,
    (continuous_const.min continuous_subtypeVal).subtype_mk _⟩
  have hA0 (x : W) : (bandHomotopy e qA (0, x)).val ∈ A := by
    rw [bandHomotopy_zero]
    exact (houter ((e.symm x).1, qA (e.symm x).2)).mpr (le_max_left _ _)
  have hJ0 (x : W) : (bandHomotopy e qJ (0, x)).val ∈ J := by
    rw [bandHomotopy_zero]
    exact (hinner ((e.symm x).1, qJ (e.symm x).2)).mpr (min_le_left _ _)
  have hAf (t : I) (x : W) (hx : x.val ∈ A) : bandHomotopy e qA (t, x) = x :=
    bandHomotopy_fixed e qA t x (Subtype.ext
      (max_eq_right ((houter (e.symm x)).mp (by simpa only [e.apply_symm_apply] using hx))))
  have hJf (t : I) (x : W) (hx : x.val ∈ J) : bandHomotopy e qJ (t, x) = x :=
    bandHomotopy_fixed e qJ t x (Subtype.ext
      (min_eq_right ((hinner (e.symm x)).mp (by simpa only [e.apply_symm_apply] using hx))))
  have hAr : B.surface.carrier ⊆ range (Subtype.val : D.surface.carrier → E4) := by
    rw [Subtype.range_coe, graft.2.2.1]
    exact subset_union_left
  have hJr : innerImage B i G ⊆ range (Subtype.val : D.surface.carrier → E4) := by
    rw [Subtype.range_coe, graft.2.2.1]
    exact subset_union_right
  let eA : A ≃ₜ B.surface.carrier := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hAr
  let eJ : J ≃ₜ innerImage B i G := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr
  exact ⟨U, V, hJ.isOpen_compl.union hW, hA.isOpen_compl.union hW, hcover,
    ⟨(collarExtension hJ hW hAJ hseam _ hA0 (bandHomotopy_one e qA) hAf).trans
      (eA.toHomotopyEquiv.trans b.coreHomotopyEquiv)⟩,
    ⟨(collarExtension hA hW ((union_comm J A).trans hAJ) (inter_comm A J ▸ hseam) _
      hJ0 (bandHomotopy_one e qJ) hJf).trans
      (eJ.trans (innerCoreHomeomorph (B := B) (i := i) hG).symm).toHomotopyEquiv⟩,
    ⟨(Homeomorph.setCongr hOverlap).toHomotopyEquiv.trans (bandOverlap e ⟨1, hr, hR⟩)⟩⟩

end ExoticS4.Movie.LeeFilling
