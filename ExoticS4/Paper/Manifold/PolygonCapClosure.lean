import ExoticS4.Paper.Manifold.PolygonCap
import ExoticS4.Paper.Manifold.BundleEuler

/-!
# Closure under the four polygon cap attachments

The cap and its annular attaching region both have rational singular Euler
characteristic zero. The open gluing preserves the Euler characteristic of
the exterior at every step (X l.692–715, 902–904).
-/

noncomputable section

open Set Topology Metric OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PolygonCap

private theorem euler_torus : HasEulerCharacteristic ℚ Torus 0 :=
  euler_circleProd (euler_circleProd (HasEulerCharacteristic.contractible (X := PUnit))) |>.homeomorph
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.prodPUnit Circle))

/-- The cap interior `T² × D²` has vanishing rational Euler characteristic. -/
theorem euler_cap : HasEulerCharacteristic ℚ Cap 0 := by
  let : ContractibleSpace disk := Metric.contractibleSpace_ball (by norm_num : (0 : ℝ) < 1)
  exact HasEulerCharacteristic.homeomorph (Homeomorph.prodAssoc Circle Circle disk).symm
    (euler_circleProd (euler_circleProd HasEulerCharacteristic.contractible))

private def annulusCoordinates : ↥annulus ≃ₜ Torus × {z : ℂ // 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} where
  toFun p := (p.val.1, ⟨p.val.2.val, p.property, mem_ball_zero_iff.mp p.val.2.property⟩)
  invFun p := ⟨(p.1, ⟨p.2.val, mem_ball_zero_iff.mpr p.2.property.2⟩), p.2.property.1⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
  continuous_invFun := ((continuous_fst).prodMk
    ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)).subtype_mk _

/-- The actual open attaching annulus has vanishing rational Euler characteristic. -/
theorem euler_annulus : HasEulerCharacteristic ℚ ↥annulus 0 :=
  HasEulerCharacteristic.homeomorph annulusCoordinates.symm
    (euler_prodAnnulus euler_torus (by norm_num) (by norm_num))

private def capOverlap {W : Type} [TopologicalSpace W] (C : Collar W) :
    ↥annulus ≃ₜ ↥(OpenGlue.leftImage C.chart ∩ OpenGlue.rightImage C.chart) :=
  (Homeomorph.setCongr C.chart_target.symm).trans (C.chart.toHomeomorphSourceTarget.symm.trans
    (((OpenGlue.isOpenEmbedding_inl (e := C.chart)).isEmbedding.homeomorphImage C.chart.source).trans
      (Homeomorph.setCongr OpenGlue.range_inl_inter_range_inr.symm)))

/-- A single marked polygon cap preserves the rational Euler characteristic
of its exterior (X l.705–715, 902–904). -/
theorem attached_hasEulerCharacteristic {W : Type} [TopologicalSpace W] (C : Collar W)
    {e : ℤ} (hW : HasEulerCharacteristic ℚ W e) : HasEulerCharacteristic ℚ (Attached C) e := by
  simpa using euler_openGlue C.chart (capOverlap C) hW euler_cap euler_annulus

/-- The four actual polygon cap attachments preserve the rational Euler
characteristic of the supplied marked exterior (X l.705–715, 902–904). -/
theorem attachedFour_hasEulerCharacteristic {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W) {e : ℤ} (hW : HasEulerCharacteristic ℚ W e) :
    HasEulerCharacteristic ℚ (AttachedFour C) e :=
  attached_hasEulerCharacteristic (fourthCollar C) (attached_hasEulerCharacteristic (thirdCollar C)
    (attached_hasEulerCharacteristic (secondCollar C) (attached_hasEulerCharacteristic (C 0) hW)))

private theorem liftCollar_mem_source {W : Type} [TopologicalSpace W] [Nonempty W]
    (A B : Collar W) {p : Attached A} :
    p ∈ (liftCollar A B).chart.source ↔ ∃ x ∈ B.chart.source, OpenGlue.inl A.chart x = p :=
  OpenGlue.mem_source_inl_trans B.chart

private theorem liftCollar_sources_disjoint {W : Type} [TopologicalSpace W] [Nonempty W]
    (A B D : Collar W) (h : Disjoint B.chart.source D.chart.source) :
    Disjoint (liftCollar A B).chart.source (liftCollar A D).chart.source := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x, hx, rfl⟩ := (liftCollar_mem_source A B).mp hp
  obtain ⟨y, hy, he⟩ := (liftCollar_mem_source A D).mp hq
  exact Set.disjoint_left.mp h hx (OpenGlue.inl_injective he ▸ hy)

/-- Lifting a collar past a disjoint cap preserves closedness of its graph.
The previous cap's open image misses the lifted attaching source. -/
theorem liftCollar_isClosed_graph {W : Type} [TopologicalSpace W] [Nonempty W]
    (A B : Collar W) (hdis : Disjoint A.chart.source B.chart.source)
    (hB : IsClosed (OpenGlue.graph B.chart)) : IsClosed (OpenGlue.graph (liftCollar A B).chart) := by
  let L := liftCollar A B
  have hl (x : W) (z : Cap) : (OpenGlue.inl A.chart x,z) ∈ OpenGlue.graph L.chart ↔
      (x,z) ∈ OpenGlue.graph B.chart := by
    have hx : OpenGlue.inl A.chart x ∈ L.chart.source ↔ x ∈ B.chart.source := by
      rw [liftCollar_mem_source A B]
      exact ⟨fun ⟨y, hy, h⟩ ↦ OpenGlue.inl_injective h ▸ hy, fun h ↦ ⟨x,h,rfl⟩⟩
    change (_ ∧ L.chart (OpenGlue.inl A.chart x) = z) ↔ _
    rw [hx]
    change (x ∈ B.chart.source ∧ B.chart ((OpenGlue.inlHomeomorph A.chart).symm
      (OpenGlue.inl A.chart x)) = z) ↔ (x ∈ B.chart.source ∧ B.chart x = z)
    rw [OpenGlue.inlHomeomorph_symm_inl]
  have hr (p : Cap) : OpenGlue.inr A.chart p ∉ L.chart.source := by
    intro hp
    obtain ⟨x, hx, he⟩ := (liftCollar_mem_source A B).mp hp
    exact Set.disjoint_left.mp hdis (OpenGlue.inl_eq_inr_iff.mp he).1 hx
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p,z⟩ hpz
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective (e := A.chart) p
  · have ho : IsOpen (Prod.map (OpenGlue.inl A.chart) (id : Cap → Cap) '' (OpenGlue.graph B.chart)ᶜ) :=
      (OpenGlue.isOpenEmbedding_inl.isOpenMap.prodMap IsOpenMap.id) _ hB.isOpen_compl
    refine Filter.mem_of_superset (ho.mem_nhds ⟨(x,z), fun h ↦ hpz ((hl x z).mpr h), rfl⟩) ?_
    rintro _ ⟨⟨x',z'⟩, h, rfl⟩ hg
    exact h ((hl x' z').mp hg)
  · have ho : IsOpen (Prod.map (OpenGlue.inr A.chart) (id : Cap → Cap) '' (univ : Set (Cap × Cap))) :=
      (OpenGlue.isOpenEmbedding_inr.isOpenMap.prodMap IsOpenMap.id) _ isOpen_univ
    refine Filter.mem_of_superset (ho.mem_nhds ⟨(y,z), mem_univ _, rfl⟩) ?_
    rintro _ ⟨⟨y',z'⟩, -, rfl⟩ hg
    exact hr y' hg.1

/-- Disjoint marked polygon collars with closed graphs give a Hausdorff
four-cap attachment (X l.692–711). -/
theorem attachedFour_t2Space_of_disjoint {W : Type} [TopologicalSpace W] [T2Space W] [Nonempty W]
    (C : Fin 4 → Collar W) (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (h : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) : T2Space (AttachedFour C) := by
  have h₁ (j : Fin 4) (hj : (0 : Fin 4) ≠ j) := liftCollar_isClosed_graph (C 0) (C j) (hdis hj) (h j)
  have hd₁ {i j : Fin 4} (hij : i ≠ j) := liftCollar_sources_disjoint (C 0) (C i) (C j) (hdis hij)
  have h₂ (j : Fin 4) (hj : (0 : Fin 4) ≠ j) (hj' : (1 : Fin 4) ≠ j) :=
    liftCollar_isClosed_graph (secondCollar C) (liftCollar (C 0) (C j)) (hd₁ hj') (h₁ j hj)
  have hd₂ := liftCollar_sources_disjoint (secondCollar C) (liftCollar (C 0) (C 2))
    (liftCollar (C 0) (C 3)) (hd₁ (show (2 : Fin 4) ≠ 3 by decide))
  exact attachedFour_t2Space C (h 0) (h₁ 1 (by decide)) (h₂ 2 (by decide) (by decide))
    (liftCollar_isClosed_graph (thirdCollar C) _ hd₂ (h₂ 3 (by decide) (by decide)))

/-- The cap truncation keeps both torus directions and the closed disk of radius `r`. -/
def capTruncation (r : ℝ) : Set Cap := {p | ‖(p.2 : ℂ)‖ ≤ r}

/-- A closed radial truncation strictly inside the unit cap is compact. -/
theorem isCompact_capTruncation {r : ℝ} (hr : r < 1) : IsCompact (capTruncation r) := by
  let D := closedBall (0 : ℂ) r
  have hc : IsCompact D := isCompact_closedBall _ _
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let i : Torus × D → Cap := fun p ↦
    (p.1, ⟨p.2.val, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr)⟩)
  have hi : Continuous i := continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  have he : range i = capTruncation r := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_closedBall_zero_iff.mp q.2.property
    · intro hp
      exact ⟨(p.1, ⟨p.2.val, mem_closedBall_zero_iff.mpr hp⟩), rfl⟩
  rw [← he]
  exact isCompact_range hi

/-- Every point of a cap's annulus is identified with its original marked
exterior point, including after the other three attachments (X l.705–712). -/
theorem includeCap_eq_exterior {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W) (j : Fin 4) {p : Cap} (hp : p ∈ annulus) :
    includeCap C j p = includeExterior C ((C j).chart.symm p) := by
  fin_cases j
  · exact congrArg (OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart ∘
      OpenGlue.inl (secondCollar C).chart) (OpenGlue.inr_eq_inl ((C 0).chart_target.symm ▸ hp))
  · exact congrArg (OpenGlue.inl (fourthCollar C).chart ∘ OpenGlue.inl (thirdCollar C).chart)
      (OpenGlue.inr_eq_inl ((secondCollar C).chart_target.symm ▸ hp))
  · exact congrArg (OpenGlue.inl (fourthCollar C).chart)
      (OpenGlue.inr_eq_inl ((thirdCollar C).chart_target.symm ▸ hp))
  · exact OpenGlue.inr_eq_inl ((fourthCollar C).chart_target.symm ▸ hp)

/-- A compact exterior truncation and uniform radial cap truncations cover the
filled space when the omitted exterior ends lie in the inner collar bands
(X l.692–712). -/
theorem attachedFour_radial_cover {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W) (K : Set W) {r : ℝ} (hr : 1 / 2 ≤ r)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hK : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) :
    includeExterior C '' K ∪ ⋃ j, includeCap C j '' capTruncation r = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨x, rfl⟩ | ⟨j,y,rfl⟩ := attachedFour_cover C p
  · obtain hx | ⟨j,hx,hrx⟩ := hK x
    · exact .inl ⟨x,hx,rfl⟩
    · apply Or.inr
      refine mem_iUnion.mpr ⟨j, (C j).chart x, hrx, ?_⟩
      exact (includeCap_eq_exterior C j ((C j).chart_target ▸ (C j).chart.map_source hx)).trans
        (congrArg (includeExterior C) ((C j).chart.left_inv hx))
  · by_cases hy : y ∈ capTruncation r
    · exact .inr (mem_iUnion.mpr ⟨j,y,hy,rfl⟩)
    · have hy' : r < ‖(y.2 : ℂ)‖ := lt_of_not_ge hy
      have ha : y ∈ annulus := hr.trans_lt hy'
      have ht : y ∈ (C j).chart.target := (C j).chart_target.symm ▸ ha
      let x := (C j).chart.symm y
      have hx : x ∈ (C j).chart.source := (C j).chart.map_target ht
      have hxx : x ∈ K := by
        rcases hK x with hk | ⟨k,hkx,hkr⟩
        · exact hk
        · have he : j = k := by
            by_contra hjk
            exact Set.disjoint_left.mp (hdis hjk) hx hkx
          subst k
          change (C j).chart ((C j).chart.symm y) ∈ capTruncation r at hkr
          rw [(C j).chart.right_inv ht] at hkr
          exact (hy hkr).elim
      exact .inl ⟨x,hxx,(includeCap_eq_exterior C j ha).symm⟩

/-- Compactness follows from an exterior truncation at any radius within the
marked cap collars (X l.692–712). -/
theorem attachedFour_compactSpace_of_radial_cover {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W) (K : Set W) {r : ℝ} (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) :
    CompactSpace (AttachedFour C) :=
  attachedFour_compactSpace C K (fun _ ↦ capTruncation r) hK
    (fun _ ↦ isCompact_capTruncation hr') (attachedFour_radial_cover C K hr hdis hcover)

private theorem connected_attached {W : Type} [TopologicalSpace W] [ConnectedSpace W] (C : Collar W) :
    ConnectedSpace (Attached C) := by
  have h : C.chart.source.Nonempty := by
    let p : Cap := (⟨1,1⟩, ⟨(3 / 4 : ℝ), by norm_num [disk, Metric.mem_ball, dist_zero_right]⟩)
    have hp : p ∈ annulus := by norm_num [annulus,p]
    exact ⟨C.chart.symm p, C.chart.map_target (C.chart_target.symm ▸ hp)⟩
  let : ContractibleSpace disk := Metric.contractibleSpace_ball (by norm_num : (0 : ℝ) < 1)
  let : PreconnectedSpace Cap := inferInstanceAs (PreconnectedSpace (Torus × disk))
  exact { toPreconnectedSpace := OpenGlue.preconnectedSpace h, toNonempty := inferInstance }

/-- A connected exterior with the four marked collars and a compact radial
truncation gives a closed smooth four-manifold (X l.692–715). -/
def closedAttachedFour {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r) : ClosedSmooth4 := by
  let : ConnectedSpace (Attached (C 0)) := connected_attached (C 0)
  let : ConnectedSpace (Attached (secondCollar C)) := connected_attached (secondCollar C)
  let : ConnectedSpace (Attached (thirdCollar C)) := connected_attached (thirdCollar C)
  let : ConnectedSpace (AttachedFour C) := connected_attached (fourthCollar C)
  exact
    { carrier := AttachedFour C
      top := inferInstance
      t2 := attachedFour_t2Space_of_disjoint C hdis hgraphs
      compact := attachedFour_compactSpace_of_radial_cover C K hr hr' hdis hK hcover
      connected := inferInstance
      charted := attachedFourChartedSpace C
      smooth := attachedFour_isManifold C hsmooth }

/-- The closed four-manifold obtained from the four polygon collars has
Euler characteristic two whenever its marked exterior has that characteristic
(X l.712–715, 902–904). -/
theorem closedAttachedFour_euler {W : Type} [TopologicalSpace W] [T2Space W] [ConnectedSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → Collar W) (K : Set W) (r : ℝ) (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hdis : Pairwise fun i j ↦ Disjoint (C i).chart.source (C j).chart.source)
    (hgraphs : ∀ j, IsClosed (OpenGlue.graph (C j).chart)) (hsmooth : ∀ j, (C j).IsSmooth)
    (hK : IsCompact K)
    (hcover : ∀ x, x ∈ K ∨ ∃ j, x ∈ (C j).chart.source ∧ (C j).chart x ∈ capTruncation r)
    (hW : HasEulerCharacteristic ℚ W 2) :
    eulerChar4 (closedAttachedFour C K r hr hr' hdis hgraphs hsmooth hK hcover) = 2 :=
  eulerChar4_eq_of_hasEulerCharacteristic _ (attachedFour_hasEulerCharacteristic C hW)

end ExoticS4.KnotBar.PolygonCap
