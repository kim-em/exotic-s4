import ExoticS4.Paper.Manifold.SatelliteExteriorOrientation
import ExoticS4.Paper.Manifold.SatelliteBoundaryOrientation
import ExoticS4.Paper.Manifold.SatelliteIntrinsicBoundary
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import ExoticS4.Paper.Manifold.CompactBarCompletion
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation

/-!
# Orienting the native pieces of the compact satellite bar

The signed attaching annulus meets the regular pants and exterior banks in its negative
and positive open half-strips. Their union contains the entire intrinsic interior. An
inward collar of the connected boundary completes the cover, and the outward boundary
orientation determines the sign of the resulting orientation of the compact bar.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open TauCeti.Manifold.Orientation AnnulusEndpoint

private abbrev Ori (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :=
  TauCeti.Manifold.Orientation (𝓡∂ 3) X (Fin 3)

section OpenUnion
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]

private theorem orientUnion (U V : Opens M) (oU : Ori U) (oV : Ori V) (hc : IsPreconnected ((U : Set M) ∩ V)) :
    Nonempty (Ori ↥(U ⊔ V)) := by
  let W := U ⊓ V
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hc
  let f := Opens.inclusion (show U ≤ U ⊔ V from le_sup_left)
  let g := Opens.inclusion (show V ≤ U ⊔ V from le_sup_right)
  let l := Opens.inclusion (show W ≤ U from inf_le_left)
  let r := Opens.inclusion (show W ≤ V from inf_le_right)
  have hf : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ f := isLocalDiffeomorph_inclusion _
  have hg : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ g := isLocalDiffeomorph_inclusion _
  have hl : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ l := isLocalDiffeomorph_inclusion _
  have hr : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ r := isLocalDiffeomorph_inclusion _
  let ol := oU.pullback (hl.contMDiff.of_le (by simp)) (hl.isInvertible_mfderiv (by simp)) (by simp)
  obtain ⟨o,he⟩ : ∃ o : Ori V, ol = o.pullback (hr.contMDiff.of_le (by simp)) (hr.isInvertible_mfderiv (by simp)) (by simp) := by
    rcases ol.eq_or_eq_neg (oV.pullback (hr.contMDiff.of_le (by simp)) (hr.isInvertible_mfderiv (by simp)) (by simp)) with h | h
    · exact ⟨oV,h⟩
    · exact ⟨-oV,by rw [pullback_neg]; exact h⟩
  constructor
  apply glue (o₁ := oU) (o₂ := o) hf hg (fun x y h ↦ Subtype.ext (congrArg (fun z : ↥(U ⊔ V) ↦ z.val) h))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : ↥(U ⊔ V) ↦ z.val) h))
  · apply eq_univ_of_forall
    intro z
    rcases z.property with h|h
    · exact Or.inl ⟨⟨z.val,h⟩,rfl⟩
    · exact Or.inr ⟨⟨z.val,h⟩,rfl⟩
  · intro x y h
    have hxy : x.val = y.val := congrArg Subtype.val h
    let w : W := ⟨x.val,x.property,hxy.symm ▸ y.property⟩
    have hy : r w = y := Subtype.ext hxy
    rw [← hy]
    exact map_orientationAt_eq_of_comp_eventuallyEq hf hg (oP := ol) (w := w) (ρ₁ := l) (ρ₂ := r)
      (isOrientationPreservingAt_pullback _ _ _ _ w)
      (by rw [he]; exact isOrientationPreservingAt_pullback _ _ _ _ w)
      ((hl w).mdifferentiableAt (by simp)) ((hr w).mdifferentiableAt (by simp)) (.of_forall fun _ ↦ rfl)

private def imageOrientation {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [FiniteDimensional ℝ E] [IsManifold J 1 X] {f : X → M}
    (hf : IsLocalDiffeomorph J (𝓡∂ 3) ∞ f) (hi : Injective f)
    (o : TauCeti.Manifold.Orientation J X (Fin 3)) :
    Ori ↥(⟨range f,hf.isOpenMap.isOpen_range⟩ : Opens M) := by
  let U : Opens M := ⟨range f,hf.isOpenMap.isOpen_range⟩
  let g : X → U := fun x ↦ ⟨f x,mem_range_self _⟩
  have hg : IsLocalDiffeomorph J (𝓡∂ 3) ∞ g := fun x ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : U → M)) (e := g) (hf x)
      (isLocalDiffeomorph_subtype_val _) (hf.contMDiff.continuous.subtype_mk _).continuousAt
  let d := hg.diffeomorphOfBijective ⟨fun _ _ h ↦ hi (congrArg Subtype.val h),fun ⟨_,x,h⟩ ↦ ⟨x,Subtype.ext h⟩⟩
  exact o.pullback (d.symm.contMDiff.of_le (by simp)) (d.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp)

end OpenUnion

open private RegularPants.cut RegularPants.cut_smooth RegularPants.cut_regular
 from ExoticS4.Paper.Manifold.SatelliteRegularPants

private def pantsOrientation : Ori RegularPants.Bank := by
  let a : TauCeti.Manifold.Orientation RegularPants.ambientModel (ℂ × ℝ) (Fin 3) :=
    (model Complex.orientation (by simp)).prod TauCeti.Manifold.Orientation.real
  exact (a.restrict RegularPants.region).scalarRegularSublevel
    (RegularPants.cut_smooth.of_le (by simp)) RegularPants.cut_regular (by simp [Module.finrank_prod])

private def pantsOpen (p : ℕ) (hp : Odd p) : Opens (Bar p hp) :=
  ⟨range (RegularPants.toBar p hp),(RegularPants.toBar_isOpenEmbedding p hp).isOpen_range⟩
private def extOpen (p : ℕ) (hp : Odd p) : Opens (Bar p hp) :=
  ⟨range (ExteriorBank.includeBank p hp),(ExteriorBank.includeBank_isOpenEmbedding p hp).isOpen_range⟩
private def seamOpen (p : ℕ) (hp : Odd p) : Opens (Bar p hp) :=
  ⟨(interiorChart p hp).source,(interiorChart p hp).open_source⟩

/-- The regular pants bank, unglued exterior bank and full open-height attaching annulus. -/
def regularDomain (p : ℕ) (hp : Odd p) : Opens (Bar p hp) := (pantsOpen p hp ⊔ seamOpen p hp) ⊔ extOpen p hp

private theorem pants_mem (p : ℕ) (hp : Odd p) (q : Pants × I) (h : q ∈ RegularPants.nativeOpen) :
    fromPants p hp q ∈ pantsOpen p hp := by
  refine ⟨RegularPants.nativeHomeomorph.symm ⟨q,h⟩,?_⟩
  exact congrArg (fun z : RegularPants.nativeOpen ↦ fromPants p hp z.val) (RegularPants.nativeHomeomorph.apply_symm_apply ⟨q,h⟩)

/-- Every intrinsic interior point belongs to the regular domain; only original face
edge circles can require one of the rounded endpoint charts. -/
theorem interior_subset_regularDomain (p : ℕ) (hp : Odd p) :
    (𝓡∂ 3).interior (Bar p hp) ⊆ regularDomain p hp := by
  intro y hy
  have H (q : Pants × I) (he : fromPants p hp q = y) : y ∈ regularDomain p hp := by
    subst y
    have hret : q ∉ retainedFaces := fun h ↦ (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp hy) ((fromPants_boundary_iff p hp q).mpr h)
    have h0 : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.property.1 fun h ↦ hret (Or.inl (Subtype.ext h.symm))
    have h1 : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.property.2 fun h ↦ hret (Or.inr (Or.inl (Subtype.ext h)))
    by_cases h : q ∈ range pantsAnnulus
    · obtain ⟨⟨u,t⟩,rfl⟩ := h
      exact Or.inl (Or.inr (interiorChart_annulus p hp u t ⟨h0,h1⟩).1)
    · apply Or.inl ∘ Or.inl
      apply pants_mem p hp q ((RegularPants.mem_nativeOpen_iff q).mpr ⟨?_,Or.inr ⟨h0,h1⟩⟩)
      exact lt_of_le_of_ne q.1.property.2.2 fun he ↦ h ((mem_outerWall q).mpr he)
  rcases (show y ∈ range (fromPants p hp) ∪ range (fromExterior p hp) from (TauCeti.TopCat.range_union_range_of_isPushout (CategoryTheory.IsPushout.of_hasPushout (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp)))).symm ▸ mem_univ y) with ⟨q,hq⟩|⟨x,hx⟩
  · exact H q hq
  · by_cases h : x ∈ range (meridionalAnnulus p hp)
    · obtain ⟨q,rfl⟩ := h
      exact H (pantsAnnulus q) (((bar_identify_iff p hp _ _).mpr ⟨q,rfl,rfl⟩).trans hx)
    · exact Or.inr ⟨⟨x,h⟩,hx⟩

private def seamOrientation (p : ℕ) (hp : Odd p) : Ori (seamOpen p hp) := by
  let o : Ori (EuclideanHalfSpace 3) := model (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation (by simp)
  let f (z : seamOpen p hp) := cornerDiffeomorph (typedChart p hp none z.val)
  have hf : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ f := fun z ↦
    ((isLocalDiffeomorph_subtype_val z).comp (hg := outer_local p hp none
      ((Set.ext_iff.mp (typedChart_middle_source p hp) _).mpr z.property))).comp (hg := cornerDiffeomorph.isLocalDiffeomorph _)
  exact (o.restrict cornerDomain).pullback (hf.contMDiff.of_le (by simp)) (hf.isInvertible_mfderiv (by simp)) (by simp)

private theorem pants_avoids_ext (p : ℕ) (hp : Odd p) {y : Bar p hp} (h : y ∈ pantsOpen p hp) :
    y ∉ range (fromExterior p hp) := by
  obtain ⟨w,rfl⟩ := h
  rintro ⟨x,hx⟩
  let q := RegularPants.nativeHomeomorph w
  obtain ⟨a,ha,-⟩ := (bar_identify_iff p hp q.val x).mp hx.symm
  have hh := ((RegularPants.mem_nativeOpen_iff q.val).mp q.property).1
  exact hh.ne ((mem_outerWall q.val).mp ⟨a,ha⟩)

private theorem ext_avoids_pants (p : ℕ) (hp : Odd p) {y : Bar p hp} (h : y ∈ extOpen p hp) :
    y ∉ range (fromPants p hp) := by
  obtain ⟨x,rfl⟩ := h
  rintro ⟨q,hq⟩
  obtain ⟨a,-,ha⟩ := (bar_identify_iff p hp q x.val).mp hq
  exact x.property ⟨a,ha⟩

open private AnnulusEndpoint.interiorBlock AnnulusEndpoint.norm_pantsPoint AnnulusEndpoint.radius
  from ExoticS4.Paper.Manifold.SatelliteAnnulusEndpoint

private theorem signs (p : ℕ) (hp : Odd p) (z : Circle × ℝ × ℝ) (hz : z ∈ interiorRegion) :
    ((interiorChart p hp).symm z ∈ pantsOpen p hp ↔ z.2.1 < 0) ∧
    ((interiorChart p hp).symm z ∈ extOpen p hp ↔ 0 < z.2.1) := by
  let x := AnnulusEndpoint.interiorBlock z hz
  have h := interiorChart_toBar p hp x (show signedProduct x ∈ interiorRegion from hz)
  have he : (interiorChart p hp).symm z = toBar p hp x := by
    change (interiorChart p hp).symm (signedProduct x) = _
    rw [← h.2,(interiorChart p hp).left_inv h.1]
  rw [he]
  have ht : height x ∈ Icc 0 1 := ⟨hz.2.1.le,hz.2.2.le⟩
  constructor
  · constructor
    · intro h
      exact lt_of_not_ge (fun hn ↦ pants_avoids_ext p hp h ((toBar_mem_exterior_iff p hp x).mpr hn))
    · intro hn
      rw [toBar_pants p hp x hn.le ht]
      apply pants_mem
      apply (RegularPants.mem_nativeOpen_iff _).mpr
      refine ⟨?_,Or.inr hz.2⟩
      change ‖(pantsPoint x : ℂ)‖ < 2
      rw [AnnulusEndpoint.norm_pantsPoint,AnnulusEndpoint.radius,min_eq_right (show normal x ≤ 0 from hn.le)]
      change 2 + z.2.1 < 2
      linarith
  · constructor
    · intro h
      exact lt_of_not_ge (fun hn ↦ ext_avoids_pants p hp h ((toBar_mem_pants_iff p hp x).mpr ⟨hn,ht⟩))
    · intro hn
      obtain ⟨v,hv⟩ := (toBar_mem_exterior_iff p hp x).mpr hn.le
      refine ⟨⟨v,?_⟩,hv⟩
      rintro ⟨a,rfl⟩
      have hh := (bar_identify_iff p hp _ _).mpr (show ∃ u, pantsAnnulus u = pantsAnnulus a ∧ meridionalAnnulus p hp u = meridionalAnnulus p hp a from ⟨a,rfl,rfl⟩)
      exact hn.not_ge ((toBar_mem_pants_iff p hp x).mp ⟨pantsAnnulus a,hh.trans hv⟩).1

private theorem bank_overlap (p : ℕ) (hp : Odd p) (pos : Bool) :
    IsPreconnected ((seamOpen p hp : Set (Bar p hp)) ∩ (if pos then extOpen p hp else pantsOpen p hp : Opens (Bar p hp))) := by
  let a := if pos then (0 : ℝ) else -(1/4)
  let b := if pos then (1/4 : ℝ) else 0
  let S : Set (Circle × ℝ × ℝ) := univ ×ˢ (Ioo a b ×ˢ Ioo 0 1)
  have hs : IsPreconnected S := isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have sub : S ⊆ interiorRegion := by
    rintro ⟨w,n,t⟩ ⟨-,hn,ht⟩
    exact ⟨by cases pos <;> simp [a,b] at hn <;> constructor <;> linarith [hn.1,hn.2],ht⟩
  let e := interiorChart p hp
  have he : e.symm '' S = ((seamOpen p hp : Set _) ∩ (if pos then extOpen p hp else pantsOpen p hp : Opens _)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzt : z ∈ e.target := (interiorChart_target p hp).symm ▸ sub hz
      refine ⟨e.map_target hzt,?_⟩
      cases pos
      · exact (signs p hp z (sub hz)).1.mpr hz.2.1.2
      · exact (signs p hp z (sub hz)).2.mpr hz.2.1.1
    · rintro ⟨hy,hb⟩
      have hz : e y ∈ interiorRegion := (interiorChart_target p hp) ▸ e.map_source hy
      refine ⟨e y,⟨mem_univ _,?_,hz.2⟩,e.left_inv hy⟩
      have HB := signs p hp (e y) hz
      change ((e.symm (e y) ∈ pantsOpen p hp ↔ _) ∧ (e.symm (e y) ∈ extOpen p hp ↔ _)) at HB
      rw [e.left_inv hy] at HB
      cases pos
      · exact ⟨hz.1.1,HB.1.mp hb⟩
      · exact ⟨HB.2.mp hb,hz.1.2⟩
  rw [← he]
  exact hs.image _ (e.continuousOn_symm.mono (fun _ hx ↦ (interiorChart_target p hp).symm ▸ sub hx))

/-- The actual regular part of the compact 3-bar carries a smooth tangent orientation.
It contains every interior point and has the two native orientations on its banks up to sign. -/
theorem exists_regularDomainOrientation (p : ℕ) (hp : Odd p) :
    Nonempty (TauCeti.Manifold.Orientation (𝓡∂ 3) (regularDomain p hp) (Fin 3)) := by
  let op : Ori (pantsOpen p hp) := imageOrientation (pants_local p hp) (RegularPants.toBar_isOpenEmbedding p hp).injective pantsOrientation
  let oe : Ori (extOpen p hp) := imageOrientation (exterior_local p hp) (ExteriorBank.includeBank_isOpenEmbedding p hp).injective
    ((ExteriorAtlas.exists_exteriorOrientation p hp).some.restrict (ExteriorBank.away p hp))
  obtain ⟨ou⟩ := orientUnion (pantsOpen p hp) (seamOpen p hp) op (seamOrientation p hp) (by
    rw [inter_comm]; exact bank_overlap p hp false)
  apply orientUnion _ _ ou oe
  have he : ((↑(pantsOpen p hp ⊔ seamOpen p hp) : Set (Bar p hp)) ∩ extOpen p hp) =
      ((seamOpen p hp : Set _) ∩ extOpen p hp) := by
    ext x; constructor
    · rintro ⟨ha,hb⟩
      rcases ha with ha|ha
      · obtain ⟨v,hv⟩ := hb
        exact (pants_avoids_ext p hp ha ⟨v.val,hv⟩).elim
      · exact ⟨ha,hb⟩
    · exact fun h ↦ ⟨Or.inr h.1,h.2⟩
  rw [he]; exact bank_overlap p hp true

open TauCeti.EuclideanHalfSpace

private def positiveDepths : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩
private def asDepth (t : positiveDepths) : normalIioOpens 1 :=
  ⟨normalRay t.val,by rw [mem_normalIioOpens,normalRay_coe_apply_of_nonneg t.property.1.le]; exact t.property.2⟩

private theorem asDepth_continuous : Continuous asDepth :=
  (continuous_normalRay.comp continuous_subtypeVal).subtype_mk _

section Extend
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2+1)) M]
  [IsManifold (𝓡∂ (2+1)) ∞ M]
local notation "B" => ModelWithCorners.boundary («I» := 𝓡∂ (2+1)) M

omit [IsManifold (𝓡∂ (2+1)) ∞ M] in
private theorem collar_overlap (c : SmoothCollar 2 ∞ M) [PreconnectedSpace B] (U : Opens M)
    (hu : (𝓡∂ (2+1)).interior M ⊆ U) : IsPreconnected ((U : Set M) ∩ range c) := by
  let : PreconnectedSpace positiveDepths := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let f (z : B × positiveDepths) := c (z.1,asDepth z.2)
  have hc : Continuous f := c.contMDiff.continuous.comp (continuous_fst.prodMk (asDepth_continuous.comp continuous_snd))
  have he : range f = range c ∩ (𝓡∂ (2+1)).interior M := by
    ext x; constructor
    · rintro ⟨⟨b,t⟩,rfl⟩
      exact ⟨mem_range_self _,(c.apply_mem_interior_iff _).mpr (by
        change (normalRay t.val).val 0 ≠ 0
        rw [normalRay_coe_apply_of_nonneg t.property.1.le]; exact t.property.1.ne')⟩
    · rintro ⟨⟨⟨b,t⟩,rfl⟩,hi⟩
      let v : positiveDepths := ⟨t.val.val 0,lt_of_le_of_ne t.val.property ((c.apply_mem_interior_iff _).mp hi).symm,
        mem_normalIioOpens.mp t.property⟩
      exact ⟨(b,v),congrArg (fun r ↦ c (b,r)) (Subtype.ext (normalRay_normalCoord t.val))⟩
  have H := (isPreconnected_range hc)
  rw [he] at H
  exact H.subset_closure (fun _ hx ↦ ⟨hu hx.2,hx.1⟩)
    (fun _ hx ↦ ((𝓡∂ (2+1)).dense_interior_of_finiteDimensional (M := M)).open_subset_closure_inter c.isOpen_range hx.2)

private theorem extendOrientation (c : SmoothCollar 2 ∞ M) [PreconnectedSpace B] (U : Opens M)
    (hu : (𝓡∂ (2+1)).interior M ⊆ U) (oU : Ori U) (ob : TauCeti.Manifold.Orientation (𝓡 2) B (Fin 2)) :
    Nonempty (Ori M) := by
  let := isManifold_boundary (n := 2) (k := ∞) M
  let V : Opens M := ⟨range c,c.isOpen_range⟩
  let half : TauCeti.Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1) (Fin 1) :=
    model (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)
  let oV : Ori V := imageOrientation c.isLocalDiffeomorph c.injective (ob.prod (half.restrict (normalIioOpens 1)))
  obtain ⟨o⟩ := orientUnion U V oU oV (collar_overlap c U hu)
  let f := (Subtype.val : ↥(U ⊔ V) → M)
  have hs : Surjective f := by
    intro x
    by_cases h : x ∈ (𝓡∂ (2+1)).interior M
    · exact ⟨⟨x,Or.inl (hu h)⟩,rfl⟩
    · have hB : x ∈ (𝓡∂ (2+1)).boundary M := by rwa [← ModelWithCorners.compl_interior]
      exact ⟨⟨x,Or.inr ⟨(⟨x,hB⟩,normalIioOpensZero one_pos),c.apply_zero _⟩⟩,rfl⟩
  let d := (isLocalDiffeomorph_subtype_val («I» := 𝓡∂ (2+1)) (n := ∞) (U := U ⊔ V)).diffeomorphOfBijective ⟨Subtype.val_injective,hs⟩
  exact ⟨o.pullback (d.symm.contMDiff.of_le (by simp)) (d.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp)⟩

end Extend

/-- The selected three-dimensional atlas in the successor dimension of the boundary. -/
local instance compactBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
/-- Smoothness for that successor-dimensional atlas. -/
local instance compactBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
/-- The induced intrinsic surface atlas used to compare orientations. -/
local instance compactBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ (2+1)).boundary (Bar p hp)) := isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The selected compact satellite 3-bar is oriented so that its induced boundary
orientation has precisely the sign of the physical rounded pants product. -/
theorem exists_barOrientation (p : ℕ) (hp : Odd p) :
    ∃ o : TauCeti.Manifold.Orientation (𝓡∂ 3) (Bar p hp) (Fin 3),
      (TauCeti.boundaryOrientation (n := 2) o).toHomologicalOrientation (n := 1) (by simp) =
        boundaryHomologicalOrientation p hp := by
  let : PathConnectedSpace ↥((𝓡∂ 3).boundary (Bar p hp)) := boundary_pathConnectedSpace p hp
  obtain ⟨ob,hb⟩ := exists_boundaryOrientation p hp
  obtain ⟨ou⟩ := exists_regularDomainOrientation p hp
  obtain ⟨c⟩ := TauCeti.nonempty_smoothCollar (n := 2) (M := Bar p hp)
  obtain ⟨o⟩ := extendOrientation c (regularDomain p hp) (interior_subset_regularDomain p hp) ou ob
  rcases (TauCeti.boundaryOrientation (n := 2) o).eq_or_eq_neg ob with h | h
  · exact ⟨o,by rwa [h]⟩
  · exact ⟨-o,by rw [TauCeti.boundaryOrientation_neg,h,neg_neg]; exact hb⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
